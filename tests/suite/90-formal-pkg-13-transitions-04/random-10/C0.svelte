<script>
	import { g, h6, h7, h8, listeners, run, t3_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e3" in:t3_0.fn onoutrostart={h6} onintroendcapture={h7} {@attach listeners([["outrostart", false, h8]])} bind:this={g.b2}></div>
