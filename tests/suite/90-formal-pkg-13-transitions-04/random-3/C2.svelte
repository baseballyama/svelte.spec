<script>
	import { g, h26, h27, h28, listeners, run, t10_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e10" in:t10_0.fn onintrostart={h26} onintroendcapture={h27} {@attach listeners([["outroend", false, h28]])} bind:this={g.b6}>
	<b>{run('effect', [["read",4]])}</b>
</div>
