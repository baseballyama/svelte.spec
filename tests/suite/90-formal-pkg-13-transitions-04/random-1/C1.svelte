<script>
	import { g, h3, h4, h5, h6, h7, listeners, look, run, t2_0, t3_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e2" in:t2_0.fn onintroend={h3} onintrostartcapture={h4}>
	<b>{run('effect', [["read",5]])}</b>
</div>
{#key look(2)[0]}
	<svelte:boundary>
		<div id="e3" in:t3_0.fn|global={t3_0.params} onintrostart={h5} onintroendcapture={h6} {@attach listeners([["outrostart", false, h7]])} bind:this={g.b1}>
			<b>{run('effect', [["read",4]])}</b>
		</div>
	{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
{/key}
