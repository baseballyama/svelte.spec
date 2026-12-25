<script>
	import { events, log } from './page.js';

	export const page = events;
</script>

<svelte:window onclick={() => log('window onclick')} onclickcapture={() => log('window onclickcapture')} onClick={() => log('window onClick')} onmy-event={() => log('window onmy-event')} on={() => log('window on')} oncapture={() => log('window oncapture')} ongotpointercapture={() => log('window ongotpointercapture')} ongotpointercapturecapture={() => log('window ongotpointercapturecapture')} />
<svelte:document onclick={() => log('document onclick')} onclickcapture={() => log('document onclickcapture')} onmyevent={() => log('document onmyevent')} on={() => log('document on')} onlostpointercapture={() => log('document onlostpointercapture')} onlostpointercapturecapture={() => log('document onlostpointercapturecapture')} />
<svelte:body onclick={() => log('body onclick')} onclickcapture={() => log('body onclickcapture')} onMyEvent={() => log('body onMyEvent')} oncapture={() => log('body oncapture')} ongotpointercapture={() => log('body ongotpointercapture')} ongotpointercapturecapture={() => log('body ongotpointercapturecapture')} />
<div data-n="a" onclick={() => log('a onclick')} onclickcapture={() => log('a onclickcapture')} on={() => log('a on')}>a</div>
