<script>
	import { g, h1, h12, h13, h14, h15, h16, h17, h2, h21, h22, h23, h24, h3, listen, listeners, look, run, t1_0, t5_0, t6_0, t8_0, t8_1, t9_0, tags, write } from './trace.svelte.js';
	import C0 from './C0.svelte';

	export { write, listen };
</script>

<svelte:boundary>
	{#if look(0).length}
		<svelte:boundary>
			<div id="e1" in:t1_0.fn onoutroend={h1} onoutrostartcapture={h2} {@attach listeners([["introstart", false, h3]])}>
				<b>{run('effect', [["read",5]])}</b>
			</div>
			{#key look(2)[0]}
				<C0 />
			{/key}
		</svelte:boundary>
	{/if}
	<svelte:boundary>
		<div id="e5" in:t5_0.fn={t5_0.params} onoutroend={h12} onoutrostartcapture={h13} {@attach listeners([["outroend", false, h14]])}>
			<b>{run('effect', [["read",4]])}</b>
		</div>
		{#each look(3) as k (k)}
			<svelte:boundary>
				<div id="e6" out:t6_0.fn|global={t6_0.params} onintrostart={h15} onoutroendcapture={h16} {@attach listeners([["introend", false, h17]])} bind:this={g.b3}>
					<b>{run('effect', [["read",4]])}</b>
				</div>
			{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
		{/each}
	{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<svelte:boundary>
	<svelte:element this={tags[look(2)[0]]} id="e8" in:t8_0.fn|global={t8_0.params} out:t8_1.fn={t8_1.params} onoutroend={h21} onintroendcapture={h22} bind:this={g.b4}>
		<div id="e9" in:t9_0.fn|global={t9_0.params} onintrostart={h23} onoutroendcapture={h24} bind:this={g.b5}></div>
	</svelte:element>
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
