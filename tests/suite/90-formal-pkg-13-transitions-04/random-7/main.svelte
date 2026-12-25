<script>
	import { g, h10, h11, h12, h13, h22, h23, h24, h4, h5, h6, h7, h8, h9, listen, listeners, look, run, t10_0, t2_0, t3_0, t3_1, t4_0, t4_1, t5_0, tags, write } from './trace.svelte.js';
	import C0 from './C0.svelte';
	import C2 from './C2.svelte';

	export { write, listen };
</script>

<svelte:boundary>
	{#if look(0).length}
		<svelte:boundary>
			<svelte:element this={tags[look(2)[0]]} id="e2" in:t2_0.fn|global onintroend={h4} onoutroendcapture={h5} bind:this={g.b0}>
				<div id="e3" in:t3_0.fn={t3_0.params} out:t3_1.fn onoutrostart={h6} onintroendcapture={h7} {@attach listeners([["introend", false, h8]])} bind:this={g.b1}>
					<svelte:boundary>
						<div id="e4" in:t4_0.fn={t4_0.params} out:t4_1.fn={t4_1.params} onintrostart={h9} onoutroendcapture={h10} {@attach listeners([["outroend", false, h11]])} bind:this={g.b2}>
							<b>{run('effect', [["read",5]])}</b>
						</div>
					{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
				</div>
				{#if look(0).length}
					<svelte:boundary>
						<div id="e5" out:t5_0.fn|global={t5_0.params} onintroend={h12} onoutrostartcapture={h13} bind:this={g.b3}></div>
					{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
				{/if}
			</svelte:element>
		{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
	{/if}
	<C0 />
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<svelte:element this={tags[look(2)[0]]} id="e10" in:t10_0.fn|global onoutroend={h22} onoutroendcapture={h23} {@attach listeners([["introend", false, h24]])} bind:this={g.b6}>
	<C2 />
</svelte:element>
