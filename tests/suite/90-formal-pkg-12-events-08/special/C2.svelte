<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onping={h(2)} onpingcapture={h(3)} onwheel={h(4)} />
<svelte:body onping={h(5)} onpingcapture={h(6)} onwheel={h(7)} />
