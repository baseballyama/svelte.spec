<script>
	import { g, listen, look, t1_0, t2_0, t3_0, write } from './trace.svelte.js';

	export { write, listen };
</script>

{#if look(0).length}
	<div id="e1" in:t1_0.fn|global={t1_0.params} bind:this={g.b0}></div>
	<div id="e2" transition:t2_0.fn|global={t2_0.params} bind:this={g.b0}></div>
{/if}
{#if look(1).length}
	<div id="e3" transition:t3_0.fn={t3_0.params}></div>
{/if}
