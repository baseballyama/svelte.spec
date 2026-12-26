<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onping={h(1)} onwheel={h(2)} />
<svelte:document onping={h(3)} onwheel={h(4)} />
<svelte:body onping={h(5)} onwheel={h(6)} />
