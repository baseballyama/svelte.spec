<script>
	import { events, log } from './page.js';

	export const page = events;
</script>

<div data-n="a" onclick={() => log('a onclick')} onClick={() => log('a onClick')} onCLICK={() => log('a onCLICK')} onmyevent={() => log('a onmyevent')} onmyEvent={() => log('a onmyEvent')} onMyEvent={() => log('a onMyEvent')} onmy-event={() => log('a onmy-event')} onfoo-bar={() => log('a onfoo-bar')} onfoo:bar={() => log('a onfoo:bar')} on-x={() => log('a on-x')} onon={() => log('a onon')} onxCapture={() => log('a onxCapture')}>a</div>
