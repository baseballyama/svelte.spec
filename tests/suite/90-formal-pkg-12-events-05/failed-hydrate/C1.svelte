<script>
	import { h } from './page.svelte.js';
	import C2 from './C2.svelte';
</script>

<svelte:window onping={h(1)} onpingcapture={h(2)} onwheel={h(3)} />
<svelte:document onping={h(4)} onpingcapture={h(5)} onwheel={h(6)} />
<svelte:body onping={h(7)} onpingcapture={h(8)} onwheel={h(9)} />
<C2 />
