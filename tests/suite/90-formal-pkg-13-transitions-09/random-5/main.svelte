<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
	const D4 = $derived([null, C2, C3][g.v5[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	<C1 {g} path="{path}" />
	{#if g.v0[0] === 1}
		{#each g.v3 as k1 (k1)}
			[e376{path}.{k1}]<div data-l="e376{path}.{k1}" transition:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
		{/each}
		<hr />
	{:else}
		{#each g.v3 as k1 (k1)}
			[e374{path}.{k1}]<div data-l="e374{path}.{k1}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} inert></div>
			[e375{path}.{k1}]<div data-l="e375{path}.{k1}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
		{/each}
		<hr />
	{/if}
{/if}
<svelte:boundary>
	<D4 {g} path="{path}" />
</svelte:boundary>
<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e382{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}>[e382{path}]
	{#key g.v2[0]}
		[e380{path}]<div data-l="e380{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d5_3)}></div>
		[e381{path}]<div data-l="e381{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v6)}></div>
	{/key}
</svelte:element>
{#each g.v3 as k1 (k1)}
	{#snippet s5()}
		[e383{path}.{k1}]<div data-l="e383{path}.{k1}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d3_1)}></div>
		[e384{path}.{k1}]<div data-l="e384{path}.{k1}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d2_5)}></div>
	{/snippet}
	{#snippet s6()}
		[e385{path}.{k1}]<div data-l="e385{path}.{k1}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} inert {@attach (node) => () => g.teardown(node.dataset.l, g.v2)}></div>
		[e386{path}.{k1}]<div data-l="e386{path}.{k1}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v6)}></div>
	{/snippet}
	{@render [null, s5, s6][g.v4[0] ?? 0]?.()}
	{#snippet s7()}
		[e387{path}.{k1}]<div data-l="e387{path}.{k1}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d6_2)}></div>
	{/snippet}
	{#snippet s8()}
		[e388{path}.{k1}]<div data-l="e388{path}.{k1}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v5)}></div>
		[e389{path}.{k1}]<div data-l="e389{path}.{k1}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d4_1)}></div>
	{/snippet}
	{@render [null, s7, s8][g.v4[0] ?? 0]?.()}
{/each}
<hr />
<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e396{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e396{path}]
	{#if g.v0[0] === 1}
		[e392{path}]<div data-l="e392{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{:else}
		[e390{path}]<div data-l="e390{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e391{path}]<div data-l="e391{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
	{#snippet s9()}
		[e393{path}]<div data-l="e393{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e394{path}]<div data-l="e394{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert {@attach (node) => () => g.teardown(node.dataset.l, g.d1_6)}></div>
	{/snippet}
	{#snippet s10()}
		[e395{path}]<div data-l="e395{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/snippet}
	{@render [null, s9, s10][g.v4[0] ?? 0]?.()}
</svelte:element>
