<script>
	import { adds, fires, h, run, s } from './page.svelte.js';
</script>

{#if s.v[0]}
	<div data-k="1" onwheel={h(4)} onping={h(5)} use:run={adds('wheel', false, 1)} {@attach fires('ping', true)} use:run={adds('ping', false, 2)} {@attach adds('pointerenter', true, 3)}></div>
{/if}
