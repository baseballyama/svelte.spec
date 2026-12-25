<script>
	import { h16, h17, h18, listeners, run, t7_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e7" transition:t7_0.fn|global={t7_0.params} onoutrostart={h16} onoutrostartcapture={h17} {@attach listeners([["introstart", false, h18]])}>
	<b>{run('effect', [["read",5]])}</b>
</div>
