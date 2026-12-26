<script>
	import { h, s } from './page.svelte.js';
	import C5 from './C5.svelte';
</script>

{#if s.v[1]}
	<C5 />
{/if}
<svelte:window onping={h(19)} onwheel={h(20)} />
<svelte:document onping={h(21)} onwheel={h(22)} />
<svelte:body onping={h(23)} onwheel={h(24)} />
