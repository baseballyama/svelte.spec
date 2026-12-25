<script>
	import { g, h10, h11, h12, h13, h14, h15, h16, h17, h23, h24, h25, listen, listeners, look, run, t4_0, t5_0, t5_1, t6_0, t9_0, tags, write } from './trace.svelte.js';
	import C0 from './C0.svelte';
	import C2 from './C2.svelte';

	export { write, listen };
</script>

<svelte:boundary>
	{#if look(0).length}
		<C0 />
	{/if}
	<div id="e4" out:t4_0.fn onintroend={h10} onoutrostartcapture={h11} {@attach listeners([["introend", false, h12]])} bind:this={g.b3}>
		<svelte:boundary>
			<div id="e5" in:t5_0.fn={t5_0.params} out:t5_1.fn|global={t5_1.params} onoutrostart={h13} onintroendcapture={h14}></div>
		{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
	</div>
	{#key look(2)[0]}
		<svelte:boundary>
			<div id="e6" out:t6_0.fn={t6_0.params} onintrostart={h15} onintroendcapture={h16} {@attach listeners([["introend", false, h17]])}>
				<b>{run('effect', [["read",5]])}</b>
			</div>
		</svelte:boundary>
	{/key}
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<svelte:boundary>
	<svelte:element this={tags[look(2)[0]]} id="e9" transition:t9_0.fn onoutrostart={h23} onoutroendcapture={h24} {@attach listeners([["introend", true, h25]])} bind:this={g.b5}>
		<C2 />
	</svelte:element>
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
