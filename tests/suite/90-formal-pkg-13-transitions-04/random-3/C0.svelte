<script>
	import { g, h1, h2, h3, h4, h5, h6, listeners, look, run, t1_0, t1_1, t2_0 } from './trace.svelte.js';
	import C1 from './C1.svelte';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e1" in:t1_0.fn|global={t1_0.params} out:t1_1.fn|global={t1_1.params} onoutroend={h1} onintrostartcapture={h2} {@attach listeners([["outroend", false, h3]])} bind:this={g.b0}>
	<b>{run('effect', [["read",4]])}</b>
</div>
{#each look(3) as k (k)}
	<svelte:boundary>
		<div id="e2" in:t2_0.fn onoutrostart={h4} onintroendcapture={h5} {@attach listeners([["introstart", true, h6]])} bind:this={g.b1}>
			<b>{run('effect', [["read",4]])}</b>
		</div>
		{#key look(2)[0]}
			<C1 />
		{/key}
	{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
{/each}
