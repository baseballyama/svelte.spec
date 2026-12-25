<script>
	import { g, h7, h8, h9, listeners, run, t3_0, t3_1 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e3" in:t3_0.fn={t3_0.params} out:t3_1.fn onintrostart={h7} onoutroendcapture={h8} {@attach listeners([["outroend", true, h9]])} bind:this={g.b1}>
	<b>{run('effect', [["read",5]])}</b>
</div>
