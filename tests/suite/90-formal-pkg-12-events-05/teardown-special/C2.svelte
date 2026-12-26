<script>
	import { h, s } from './page.svelte.js';
	import C3 from './C3.svelte';
</script>

<svelte:window onping={h(2)} onwheel={h(3)} />
<svelte:body onping={h(4)} />
{#if s.v[1]}
	<C3 />
{/if}
