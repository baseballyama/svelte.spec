<script>
	import { h } from './page.svelte.js';
	import C6 from './C6.svelte';
</script>

<div data-k="19" onpointerentercapture={h(40)} onpointerenter={h(41)}>
	<audio data-k="20" onping={h(38)} onpointerentercapture={h(39)}></audio>
</div>
<div data-k="21" onwheel={h(42, 'stop')}></div>
<svelte:body onpointerdowncapture={h(47)} onping={h(48)} />
<C6 />
