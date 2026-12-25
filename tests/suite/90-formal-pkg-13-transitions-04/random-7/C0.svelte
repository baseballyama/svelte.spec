<script>
	import { h14, h15, look, run, t6_0 } from './trace.svelte.js';
	import C1 from './C1.svelte';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e6" out:t6_0.fn|global={t6_0.params} onoutroend={h14} onoutrostartcapture={h15}>
	<b>{run('effect', [["read",5]])}</b>
</div>
{#key look(2)[0]}
	<C1 />
{/key}
