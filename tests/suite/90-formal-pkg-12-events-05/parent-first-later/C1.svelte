<script>
	import { h, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
</script>

{#if s.v[0]}
	<C2 />
{/if}
<C4 />
<svelte:window onping={h(25)} onwheel={h(26)} />
<svelte:document onping={h(27)} onwheel={h(28)} />
<svelte:body onping={h(29)} onwheel={h(30)} />
