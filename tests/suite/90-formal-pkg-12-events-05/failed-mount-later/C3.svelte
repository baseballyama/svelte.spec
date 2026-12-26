<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onping={h(4)} onpingcapture={h(5)} onwheel={h(6)} />
<svelte:document onping={h(7)} onpingcapture={h(8)} onwheel={h(9)} />
<svelte:body onping={h(10)} onpingcapture={h(11)} onwheel={h(12)} />
