<script>
	import { g, h10, h11, h9, listeners, run, t4_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e4" in:t4_0.fn|global={t4_0.params} onoutroend={h9} onoutrostartcapture={h10} {@attach listeners([["introend", false, h11]])} bind:this={g.b2}></div>
