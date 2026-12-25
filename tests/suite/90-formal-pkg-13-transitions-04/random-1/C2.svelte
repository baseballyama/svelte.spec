<script>
	import { g, h26, h27, h28, listeners, run, t11_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e11" in:t11_0.fn={t11_0.params} onintrostart={h26} onoutroendcapture={h27} {@attach listeners([["introstart", false, h28]])} bind:this={g.b5}></div>
