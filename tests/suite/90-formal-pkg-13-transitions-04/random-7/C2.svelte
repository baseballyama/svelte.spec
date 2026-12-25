<script>
	import { g, h25, h26, run, t11_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e11" transition:t11_0.fn|global={t11_0.params} onoutrostart={h25} onintrostartcapture={h26} bind:this={g.b7}>
	<b>{run('effect', [["read",4]])}</b>
</div>
