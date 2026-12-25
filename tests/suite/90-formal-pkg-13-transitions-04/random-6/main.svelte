<script>
	import { g, h1, h10, h11, h12, h2, h25, h26, h27, h28, h29, h3, h30, h31, h32, h33, h34, h35, h36, h4, h5, h6, h7, h8, h9, listen, listeners, look, run, t10_0, t11_0, t12_0, t12_1, t13_0, t14_0, t14_1, t1_0, t2_0, t2_1, t3_0, t3_1, t4_0, t4_1, t5_0, t5_1, tags, write } from './trace.svelte.js';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';

	export { write, listen };
</script>

<svelte:boundary>
	{#if look(0).length}
		<svelte:boundary>
			<div id="e1" out:t1_0.fn|global={t1_0.params} onoutroend={h1} onintrostartcapture={h2} {@attach listeners([["introstart", false, h3]])} bind:this={g.b0}>
				<svelte:boundary>
					<div id="e2" in:t2_0.fn|global out:t2_1.fn|global={t2_1.params} onintrostart={h4} onintroendcapture={h5} bind:this={g.b1}>
						<div id="e3" in:t3_0.fn|global out:t3_1.fn onoutrostart={h6} onintroendcapture={h7}></div>
					</div>
					{#if look(1).length}
						<svelte:boundary>
							<div id="e4" in:t4_0.fn|global={t4_0.params} out:t4_1.fn={t4_1.params} onoutrostart={h8} onoutroendcapture={h9} {@attach listeners([["introend", false, h10]])} bind:this={g.b2}></div>
						</svelte:boundary>
					{/if}
				</svelte:boundary>
			</div>
			{#each look(3) as k (k)}
				<div id="e5" in:t5_0.fn out:t5_1.fn|global={t5_1.params} onoutrostart={h11} onoutrostartcapture={h12} bind:this={g.b3}>
					<C0 />
				</div>
				{#key look(2)[0]}
					<C1 />
				{/key}
			{/each}
		{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
	{/if}
	<svelte:boundary>
		<svelte:element this={tags[look(2)[0]]} id="e10" out:t10_0.fn onintroend={h25} onintrostartcapture={h26} bind:this={g.b6}>
			<div id="e11" out:t11_0.fn onoutroend={h27} onintroendcapture={h28} {@attach listeners([["introend", false, h29]])} bind:this={g.b7}>
				<b>{run('effect', [["read",5]])}</b>
			</div>
		</svelte:element>
	</svelte:boundary>
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<div id="e12" in:t12_0.fn|global out:t12_1.fn onoutrostart={h30} onintrostartcapture={h31} bind:this={g.b8}>
	<svelte:boundary>
		<div id="e13" transition:t13_0.fn onoutrostart={h32} onoutrostartcapture={h33} bind:this={g.b9}>
			<b>{run('effect', [["read",5]])}</b>
		</div>
	{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
</div>
{#if look(0).length}
	<svelte:boundary>
		<div id="e14" in:t14_0.fn|global={t14_0.params} out:t14_1.fn|global onintroend={h34} onoutrostartcapture={h35} {@attach listeners([["introstart", false, h36]])}></div>
	</svelte:boundary>
{/if}
