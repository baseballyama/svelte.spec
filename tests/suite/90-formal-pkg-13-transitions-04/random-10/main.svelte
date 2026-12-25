<script>
	import { g, h1, h10, h11, h12, h13, h19, h2, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h3, h30, h31, h4, h5, h9, listen, listeners, look, run, t10_0, t11_0, t12_0, t1_0, t2_0, t4_0, t4_1, t5_0, t5_1, t8_0, t9_0, tags, write } from './trace.svelte.js';
	import C0 from './C0.svelte';

	export { write, listen };
</script>

<svelte:boundary>
	{#if look(0).length}
		<svelte:boundary>
			<div id="e1" in:t1_0.fn onintrostart={h1} onoutroendcapture={h2} bind:this={g.b0}>
				<div id="e2" in:t2_0.fn|global={t2_0.params} onintrostart={h3} onintroendcapture={h4} {@attach listeners([["outroend", false, h5]])} bind:this={g.b1}>
					<b>{run('effect', [["read",4]])}</b>
				</div>
				{#if look(0).length}
					<C0 />
				{/if}
			</div>
			{#if look(1).length}
				<div id="e4" in:t4_0.fn={t4_0.params} out:t4_1.fn={t4_1.params} onintroend={h9} onoutrostartcapture={h10} bind:this={g.b3}>
					<b>{run('effect', [["read",4]])}</b>
				</div>
				{#if look(1).length}
					<div id="e5" in:t5_0.fn|global out:t5_1.fn|global onoutrostart={h11} onintroendcapture={h12} {@attach listeners([["outrostart", false, h13]])} bind:this={g.b4}>
						<b>{run('effect', [["read",5]])}</b>
					</div>
				{/if}
			{/if}
		{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
	{/if}
	<svelte:element this={tags[look(2)[0]]} id="e8" out:t8_0.fn={t8_0.params} onintroend={h19} onintroendcapture={h20} {@attach listeners([["introend", false, h21]])} bind:this={g.b6}>
		<div id="e9" transition:t9_0.fn={t9_0.params} onintroend={h22} onoutrostartcapture={h23}>
			<b>{run('effect', [["read",5]])}</b>
		</div>
	</svelte:element>
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<svelte:boundary>
	<div id="e10" transition:t10_0.fn onintroend={h24} onintroendcapture={h25} bind:this={g.b7}>
		<div id="e11" transition:t11_0.fn={t11_0.params} onoutroend={h26} onintroendcapture={h27} {@attach listeners([["outrostart", false, h28]])}>
			<b>{run('effect', [["read",5]])}</b>
		</div>
	</div>
	{#key look(2)[0]}
		<div id="e12" transition:t12_0.fn onoutrostart={h29} onoutrostartcapture={h30} {@attach listeners([["introend", false, h31]])} bind:this={g.b8}>
			<b>{run('effect', [["read",5]])}</b>
		</div>
	{/key}
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
