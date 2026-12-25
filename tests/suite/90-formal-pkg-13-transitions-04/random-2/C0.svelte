<script>
	import { g, h10, h11, h12, h13, h14, h15, h16, h9, listeners, look, run, t5_0, t5_1, t6_0, t7_0, tags } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<svelte:element this={tags[look(2)[0]]} id="e5" in:t5_0.fn|global={t5_0.params} out:t5_1.fn|global={t5_1.params} onintrostart={h9} onintroendcapture={h10} {@attach listeners([["introstart", true, h11]])} bind:this={g.b2}>
	<svelte:boundary>
		<div id="e6" in:t6_0.fn onintrostart={h12} onoutrostartcapture={h13} {@attach listeners([["introend", false, h14]])} bind:this={g.b3}>
			<b>{run('effect', [["read",5]])}</b>
		</div>
		{#if look(0).length}
			<svelte:boundary>
				<div id="e7" transition:t7_0.fn|global={t7_0.params} onintrostart={h15} onoutrostartcapture={h16} bind:this={g.b4}>
					<b>{run('effect', [["read",5]])}</b>
				</div>
			</svelte:boundary>
		{/if}
	</svelte:boundary>
</svelte:element>
