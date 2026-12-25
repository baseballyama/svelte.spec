<script>
	import { g, h12, h13, h14, h15, h16, h23, h24, h25, listen, listeners, look, run, t10_0, t6_0, t7_0, tags, write } from './trace.svelte.js';
	import C0 from './C0.svelte';
	import C2 from './C2.svelte';

	export { write, listen };
</script>

<svelte:boundary>
	{#if look(0).length}
		<C0 />
	{/if}
	<svelte:element this={tags[look(2)[0]]} id="e6" out:t6_0.fn|global={t6_0.params} onoutrostart={h12} onoutrostartcapture={h13} {@attach listeners([["introend", false, h14]])} bind:this={g.b3}>
		<svelte:boundary>
			<div id="e7" transition:t7_0.fn={t7_0.params} onoutrostart={h15} onintroendcapture={h16}>
				<b>{run('effect', [["read",5]])}</b>
			</div>
		{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
	</svelte:element>
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<svelte:boundary>
	<svelte:element this={tags[look(2)[0]]} id="e10" transition:t10_0.fn onintroend={h23} onintrostartcapture={h24} {@attach listeners([["introend", false, h25]])}>
		<C2 />
	</svelte:element>
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
