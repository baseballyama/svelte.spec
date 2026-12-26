<script>
	import { h } from './page.svelte.js';
</script>

<svelte:body onpingcapture={h(3)} onpointerenter={h(4)} />
<audio data-k="2" onping={h(1)} onwheelcapture={h(2)}></audio>
