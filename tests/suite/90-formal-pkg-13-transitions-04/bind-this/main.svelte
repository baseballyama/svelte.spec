<script>
	import { g, listen, look, t1_0, t2_0, t3_0, t4_0, t4_1, t7_0, t8_0, t9_0, tags, write } from './trace.svelte.js';
	import C0 from './C0.svelte';

	export { write, listen };
</script>

<div id="e1" transition:t1_0.fn={t1_0.params} bind:this={g.b0}>
	<div id="e2" in:t2_0.fn={t2_0.params} bind:this={g.b1}></div>
</div>
{#if look(0).length}
	<div id="e3" transition:t3_0.fn={t3_0.params} bind:this={g.b2}>
		<svelte:boundary>
			<div id="e4" in:t4_0.fn|global={t4_0.params} out:t4_1.fn={t4_1.params} bind:this={g.b3}></div>
		{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
		<C0 />
	</div>
{/if}
{#each look(2) as k (k)}
	<div id="e7" in:t7_0.fn|global={t7_0.params} bind:this={g.b6}></div>
{/each}
<svelte:element this={tags[look(4)[0]]} id="e8" in:t8_0.fn={t8_0.params} bind:this={g.b7}>
	<div id="e9" in:t9_0.fn={t9_0.params} bind:this={g.b8}></div>
</svelte:element>
