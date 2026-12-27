<script>
	import { h } from './page.svelte.js';
</script>

<svelte:document onplay={h(4)} onwheel={h(5)} onping={h(6)} />
<svelte:body onplay={h(7)} onwheel={h(8)} onping={h(9)} />
