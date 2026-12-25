<script>
	import { h13, h14, h15, listeners, run, t6_0, t6_1 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e6" in:t6_0.fn={t6_0.params} out:t6_1.fn onintroend={h13} onoutroendcapture={h14} {@attach listeners([["introstart", false, h15]])}>
	<b>{run('effect', [["read",5]])}</b>
</div>
