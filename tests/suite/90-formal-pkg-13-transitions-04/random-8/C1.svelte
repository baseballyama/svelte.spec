<script>
	import { g, h6, h7, h8, listeners, run, t3_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e3" out:t3_0.fn|global onoutrostart={h6} onoutroendcapture={h7} {@attach listeners([["outrostart", true, h8]])} bind:this={g.b1}></div>
