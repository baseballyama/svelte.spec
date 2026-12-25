<script>
	import { h0, h1, h10, h11, h12, h13, h2, h20, h21, h22, h23, h3, listen, listeners, look, run, t1_0, t2_0, t2_1, tags, write } from './trace.svelte.js';
	import C0 from './C0.svelte';

	export { write, listen };
</script>

{#if look(4).length}
	<svelte:element this={tags[look(0)[0]]} id="e1" transition:t1_0.fn|global={t1_0.params} onintrostart={h0} onintroend={h1} onoutrostart={h2} onoutroend={h3} {@attach listeners([["introstart", false, h20], ["introend", false, h21], ["outrostart", false, h22], ["outroend", false, h23]])}>
		<div id="e2" in:t2_0.fn={t2_0.params} out:t2_1.fn={t2_1.params} {@attach listeners([["introstart", false, h10], ["introend", false, h11], ["outrostart", false, h12], ["outroend", false, h13]])}></div>
	</svelte:element>
	<b>{run('effect', [["track"],["read",3]])}</b>
	<C0 />
{/if}
