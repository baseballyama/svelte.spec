<script>
	import { g, h17, h18, h19, h20, h21, h22, h23, h24, listeners, look, run, t10_0, t10_1, t8_0, t9_0 } from './trace.svelte.js';

	$effect(() => {
		run('effect', [["der",0],["owner"]]);
	});
</script>

<div id="e8" in:t8_0.fn onoutroend={h17} onoutrostartcapture={h18} bind:this={g.b5}>
	<svelte:boundary>
		<div id="e9" out:t9_0.fn|global onintroend={h19} onoutroendcapture={h20} {@attach listeners([["introstart", true, h21]])}>
			<b>{run('effect', [["read",5]])}</b>
		</div>
	{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
</div>
{#if look(1).length}
	<div id="e10" in:t10_0.fn|global={t10_0.params} out:t10_1.fn|global onoutroend={h22} onoutrostartcapture={h23} {@attach listeners([["introend", true, h24]])} bind:this={g.b6}>
		<b>{run('effect', [["read",5]])}</b>
	</div>
{/if}
