<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onwheel={h(60, 'stop')} onpointerentercapture={h(61)} />
<div data-k="25" onpointerdowncapture={h(58)}></div>
<audio data-k="26" onpointerenter={h(59, 'stop')}></audio>
<svelte:body onpingcapture={h(62)} />
