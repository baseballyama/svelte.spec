<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onping={h(31)} onpingcapture={h(32)} onwheel={h(33)} />
<svelte:document onping={h(34)} onpingcapture={h(35)} onwheel={h(36)} />
<svelte:body onping={h(37)} onpingcapture={h(38)} onwheel={h(39)} />
