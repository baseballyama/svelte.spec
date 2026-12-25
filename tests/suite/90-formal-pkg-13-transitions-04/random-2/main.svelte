<script>
	import { g, h25, h26, h27, h28, h29, listen, listeners, look, run, t11_0, t11_1, t12_0, write } from './trace.svelte.js';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';

	export { write, listen };
</script>

<svelte:boundary>
	{#if look(0).length}
		<C0 />
	{/if}
	<C1 />
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<svelte:boundary>
	<div id="e11" in:t11_0.fn={t11_0.params} out:t11_1.fn|global={t11_1.params} onintrostart={h25} onoutrostartcapture={h26} {@attach listeners([["outrostart", true, h27]])}>
		<b>{run('effect', [["read",4]])}</b>
	</div>
	{#if look(0).length}
		<div id="e12" transition:t12_0.fn|global onoutrostart={h28} onoutrostartcapture={h29} bind:this={g.b7}></div>
	{/if}
</svelte:boundary>
