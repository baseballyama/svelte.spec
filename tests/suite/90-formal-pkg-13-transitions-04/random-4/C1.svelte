<script>
	import { h4, h5, h6, listeners, look, run, t2_0 } from './trace.svelte.js';
	import C2 from './C2.svelte';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e2" transition:t2_0.fn={t2_0.params} onintrostart={h4} onintroendcapture={h5} {@attach listeners([["introstart", true, h6]])}>
	<b>{run('effect', [["read",5]])}</b>
</div>
{#if look(1).length}
	<C2 />
{/if}
