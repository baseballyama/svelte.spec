<script>
	import { g, h10, h11, h12, h16, h17, h18, h19, h20, h21, h22, listen, listeners, look, run, t4_0, t6_0, t7_0, t7_1, t8_0, write } from './trace.svelte.js';
	import C0 from './C0.svelte';
	import C3 from './C3.svelte';

	export { write, listen };
</script>

<svelte:boundary>
	{#if look(0).length}
		<C0 />
	{/if}
	<svelte:boundary>
		<div id="e4" in:t4_0.fn|global onintroend={h10} onintrostartcapture={h11} {@attach listeners([["outroend", false, h12]])} bind:this={g.b2}>
			<b>{run('effect', [["read",5]])}</b>
		</div>
		{#if look(0).length}
			<C3 />
		{/if}
	{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<div id="e6" out:t6_0.fn={t6_0.params} onoutroend={h16} onintrostartcapture={h17} {@attach listeners([["introend", false, h18]])}>
	<svelte:boundary>
		<div id="e7" in:t7_0.fn={t7_0.params} out:t7_1.fn|global={t7_1.params} onoutrostart={h19} onintrostartcapture={h20} bind:this={g.b4}></div>
	</svelte:boundary>
</div>
{#key look(2)[0]}
	<svelte:boundary>
		<div id="e8" transition:t8_0.fn|global={t8_0.params} onoutroend={h21} onoutrostartcapture={h22} bind:this={g.b5}></div>
	{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
{/key}
