#include <ogmr/ogmr.h>

int main(void) {
    OgmrContext context = NULL;
    if (ogmrContextCreate(NULL, &context) != OGMR_STATUS_OK || !context) {
        return 1;
    }
    ogmrContextAddRef(context);
    ogmrContextRelease(context);
    ogmrContextRelease(context);
    return 0;
}
