#include <ogmr/ogmr.h>
#include <ogmr/ogmr.h>

typedef OgmrStatus (OGMR_CALL *CreateContext)(const OgmrContextDesc *, OgmrContext *);
_Static_assert(_Generic(&ogmrContextCreate, CreateContext: 1, default: 0),
               "Unexpected ogmrContextCreate signature");
