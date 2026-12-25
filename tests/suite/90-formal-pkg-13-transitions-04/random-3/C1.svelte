<script>
	import { g, h7, h8, h9, listeners, run, t3_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e3" in:t3_0.fn|global onoutrostart={h7} onoutrostartcapture={h8} {@attach listeners([["outroend", false, h9]])} bind:this={g.b2}></div>
