#include <ogmr/ogmr.h>
#include <ogmr/ogmr.h>

#include <type_traits>

using CreateContext = OgmrStatus (OGMR_CALL *)(const OgmrContextDesc *, OgmrContext *);
static_assert(std::is_same_v<decltype(&ogmrContextCreate), CreateContext>);
