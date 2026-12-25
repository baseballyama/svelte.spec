<script>
	import { g, look, run, t5_0, t6_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["bread",4]]);
	});
</script>

<div id="e5" in:t5_0.fn|global={t5_0.params} bind:this={g.b4}>
	{#key look(1)[0]}
		<div id="e6" transition:t6_0.fn|global={t6_0.params} bind:this={g.b5}></div>
	{/key}
</div>
