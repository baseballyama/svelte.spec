<script>
	import { g, h1, h10, h11, h12, h13, h14, h2, h5, h6, h7, h8, h9, listen, listeners, look, run, t1_0, t3_0, t3_1, t4_0, t5_0, t6_0, tags, write } from './trace.svelte.js';
	import C0 from './C0.svelte';

	export { write, listen };
</script>

<svelte:boundary>
	{#if look(0).length}
		<svelte:boundary>
			<div id="e1" in:t1_0.fn={t1_0.params} onoutrostart={h1} onoutroendcapture={h2}>
				<b>{run('effect', [["read",5]])}</b>
			</div>
			{#if look(0).length}
				<svelte:boundary>
					<svelte:element this={tags[look(2)[0]]} id="e3" in:t3_0.fn|global out:t3_1.fn|global={t3_1.params} onintrostart={h5} onoutroendcapture={h6}>
						<svelte:boundary>
							<div id="e4" in:t4_0.fn={t4_0.params} onoutrostart={h7} onintrostartcapture={h8} {@attach listeners([["introend", true, h9]])} bind:this={g.b1}></div>
						</svelte:boundary>
					</svelte:element>
				</svelte:boundary>
			{/if}
		</svelte:boundary>
	{/if}
	<svelte:boundary>
		<div id="e5" out:t5_0.fn onintroend={h10} onintrostartcapture={h11}>
			<b>{run('effect', [["read",4]])}</b>
		</div>
		{#if look(0).length}
			<div id="e6" transition:t6_0.fn|global={t6_0.params} onintrostart={h12} onintrostartcapture={h13} {@attach listeners([["introend", true, h14]])} bind:this={g.b2}>
				<b>{run('effect', [["read",4]])}</b>
			</div>
		{/if}
	{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<C0 />
