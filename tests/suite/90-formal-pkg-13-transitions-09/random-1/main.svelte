<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
	const D8 = $derived([null, C2, C4][g.v5[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	[e280{path}]<div data-l="e280{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d4_3)}>
		<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e277{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}>[e277{path}]
			[e275{path}]<div data-l="e275{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
			[e276{path}]<div data-l="e276{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		</svelte:element>
		{#if g.v0[0] === 1}
			[e279{path}]<div data-l="e279{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} inert></div>
		{:else}
			[e278{path}]<div data-l="e278{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/if}
	</div>
	<C1 {g} path="{path}" />
{/if}
<D8 {g} path="{path}" />
[e298{path}]<div data-l="e298{path}" transition:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}>
	{#snippet s9()}
		[e296{path}]<div data-l="e296{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} inert {@attach (node) => () => g.teardown(node.dataset.l, g.d3_2)}></div>
		[e297{path}]<div data-l="e297{path}" transition:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	{/snippet}
	{@render s9()}
</div>
{#each g.v3 as k1 (k1)}
	{#each g.v3 as k2 (k2)}
		[e299{path}.{k1}.{k2}]<div data-l="e299{path}.{k1}.{k2}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/each}
	<hr />
{/each}
<hr />
<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e304{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e304{path}]
	{#if g.v0[0] === 1}
		[e301{path}]<div data-l="e301{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v3)}></div>
	{:else}
		[e300{path}]<div data-l="e300{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
	{#key g.v2[0]}
		[e302{path}]<div data-l="e302{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert></div>
		[e303{path}]<div data-l="e303{path}" {@attach (node) => () => g.teardown(node.dataset.l, g.d4_4)}></div>
	{/key}
</svelte:element>
