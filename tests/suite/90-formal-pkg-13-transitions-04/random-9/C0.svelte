<script>
	import { g, h15, h16, h17, h18, h19, listeners, look, run, t7_0, t8_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e7" transition:t7_0.fn|global={t7_0.params} onintrostart={h15} onintroendcapture={h16} {@attach listeners([["outroend", false, h17]])}>
	<b>{run('effect', [["read",4]])}</b>
</div>
{#if look(1).length}
	<svelte:boundary>
		<div id="e8" out:t8_0.fn onintroend={h18} onintrostartcapture={h19} bind:this={g.b3}></div>
	</svelte:boundary>
{/if}
