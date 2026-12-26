<script>
	import { h, s } from './page.svelte.js';
	import C3 from './C3.svelte';
</script>

{#if s.v[1]}
	<C3 />
{/if}
<svelte:window onping={h(7)} onwheel={h(8)} />
<svelte:document onping={h(9)} onwheel={h(10)} />
<svelte:body onping={h(11)} onwheel={h(12)} />
