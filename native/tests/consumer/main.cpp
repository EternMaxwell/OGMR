#include <ogmr/ogmr.h>

int main() {
    constexpr OgmrStringView json{
        R"({"format":"ogmr-lexicon/1.0.0","measures":[{"name":"length"}]})", OGMR_STRLEN};
    OgmrContext context{};
    OgmrLexiconBuilder builder{};
    OgmrLexicon lexicon{};
    const bool ok = ogmrContextCreate(nullptr, &context) == OGMR_STATUS_OK &&
        ogmrLexiconBuilderCreate(context, &builder) == OGMR_STATUS_OK &&
        ogmrLexiconBuilderLoadJson(builder, 0, nullptr, json, nullptr) == OGMR_STATUS_OK &&
        ogmrLexiconBuilderBuild(builder, &lexicon) == OGMR_STATUS_OK &&
        ogmrLexiconGetMeasureCount(lexicon) == 1;
    ogmrLexiconRelease(lexicon);
    ogmrLexiconBuilderRelease(builder);
    ogmrContextRelease(context);
    return ok ? 0 : 1;
}
