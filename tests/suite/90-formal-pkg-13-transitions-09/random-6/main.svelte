<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
	const D3 = $derived([null, C1, C2][g.v5[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	[e402{path}]<div data-l="e402{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v1)}>
		{#if g.v1[0] === 1}
			[e398{path}]<div data-l="e398{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d3_5)}></div>
		{:else}
			[e397{path}]<div data-l="e397{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/if}
		<D3 {g} path="{path}" />
	</div>
	{#key g.v2[0]}
		<svelte:boundary>
			[e403{path}]<div data-l="e403{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start}></div>
			[e404{path}]<div data-l="e404{path}" transition:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
		</svelte:boundary>
	{/key}
{/if}
{#snippet s4()}
	{#each g.v3 as k1 (k1)}
		[e405{path}.{k1}]<div data-l="e405{path}.{k1}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start} inert {@attach (node) => () => g.teardown(node.dataset.l, g.d1_2)}></div>
	{/each}
	<hr />
{/snippet}
{@render s4()}
{#each g.v3 as k1 (k1)}
	{#key g.v2[0]}
		[e406{path}.{k1}]<div data-l="e406{path}.{k1}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert></div>
	{/key}
{/each}
<hr />
<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e412{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e412{path}]
	[e408{path}]<div data-l="e408{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v0)}>
		[e407{path}]<div data-l="e407{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert></div>
	</div>
	{#if g.v1[0] === 1}
		[e411{path}]<div data-l="e411{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start}></div>
	{:else}
		[e409{path}]<div data-l="e409{path}" {@attach (node) => () => g.teardown(node.dataset.l, g.v2)}></div>
		[e410{path}]<div data-l="e410{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start} inert {@attach (node) => () => g.teardown(node.dataset.l, g.v0)}></div>
	{/if}
</svelte:element>
