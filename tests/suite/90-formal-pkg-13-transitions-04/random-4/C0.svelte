<script>
	import { g, h1, h2, h3, listeners, look, run, t1_0, t1_1 } from './trace.svelte.js';
	import C1 from './C1.svelte';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e1" in:t1_0.fn|global={t1_0.params} out:t1_1.fn|global onintrostart={h1} onintroendcapture={h2} {@attach listeners([["outroend", true, h3]])} bind:this={g.b0}>
	<b>{run('effect', [["read",5]])}</b>
</div>
{#key look(2)[0]}
	<C1 />
{/key}
