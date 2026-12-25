<script>
	import { g, h13, h14, h15, listeners, run, t5_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e5" transition:t5_0.fn={t5_0.params} onoutroend={h13} onoutrostartcapture={h14} {@attach listeners([["introstart", false, h15]])} bind:this={g.b3}></div>
