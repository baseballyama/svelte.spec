<script>
	import { g, h4, h5, look, run, t2_0 } from './trace.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e2" in:t2_0.fn={t2_0.params} onintroend={h4} onoutroendcapture={h5} bind:this={g.b0}>
	<C1 />
</div>
{#if look(0).length}
	<C2 />
{/if}
