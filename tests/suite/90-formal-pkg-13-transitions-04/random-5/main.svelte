<script>
	import { g, h1, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h2, h20, h21, h22, h23, h24, h3, h6, h7, h8, h9, listen, listeners, look, run, t1_0, t3_0, t4_0, t5_0, t6_0, t7_0, t8_0, t9_0, tags, write } from './trace.svelte.js';

	export { write, listen };
</script>

<svelte:boundary>
	{#if look(0).length}
		<svelte:boundary>
			<div id="e1" transition:t1_0.fn|global onoutrostart={h1} onintroendcapture={h2} {@attach listeners([["outroend", false, h3]])} bind:this={g.b0}>
				<b>{run('effect', [["read",4]])}</b>
			</div>
			{#if look(1).length}
				<svelte:element this={tags[look(2)[0]]} id="e3" out:t3_0.fn={t3_0.params} onoutroend={h6} onoutrostartcapture={h7} {@attach listeners([["introstart", false, h8]])}>
					<svelte:boundary>
						<div id="e4" transition:t4_0.fn={t4_0.params} onoutrostart={h9} onoutrostartcapture={h10}></div>
					</svelte:boundary>
				</svelte:element>
			{/if}
		</svelte:boundary>
	{/if}
	<svelte:boundary>
		<div id="e5" transition:t5_0.fn|global={t5_0.params} onintroend={h11} onintroendcapture={h12} {@attach listeners([["outroend", true, h13]])} bind:this={g.b2}>
			<b>{run('effect', [["read",4]])}</b>
		</div>
		{#if look(1).length}
			<svelte:boundary>
				<div id="e6" in:t6_0.fn onoutrostart={h14} onintroendcapture={h15} {@attach listeners([["outroend", true, h16]])}>
					<b>{run('effect', [["read",5]])}</b>
				</div>
			</svelte:boundary>
		{/if}
	</svelte:boundary>
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<svelte:boundary>
	<div id="e7" out:t7_0.fn|global={t7_0.params} onoutrostart={h17} onintroendcapture={h18} {@attach listeners([["introend", true, h19]])} bind:this={g.b3}>
		<svelte:boundary>
			<div id="e8" in:t8_0.fn|global onoutrostart={h20} onoutrostartcapture={h21} bind:this={g.b4}></div>
		{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
	</div>
	{#key look(2)[0]}
		<div id="e9" out:t9_0.fn|global onoutrostart={h22} onintrostartcapture={h23} {@attach listeners([["introstart", false, h24]])}></div>
	{/key}
</svelte:boundary>
