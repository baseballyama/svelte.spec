<script>
	import { g, h16, h17, run, t7_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e7" out:t7_0.fn onoutroend={h16} onoutroendcapture={h17} bind:this={g.b4}>
	<b>{run('effect', [["read",5]])}</b>
</div>
