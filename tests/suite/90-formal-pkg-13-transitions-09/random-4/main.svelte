<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
	const D3 = $derived([null, C1, C2][g.v5[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	{#key g.v2[0]}
		[e346{path}]<div data-l="e346{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start}>
			[e345{path}]<div data-l="e345{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert></div>
		</div>
	{/key}
	{#key g.v2[0]}
		<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e349{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}>[e349{path}]
			[e347{path}]<div data-l="e347{path}"></div>
			[e348{path}]<div data-l="e348{path}"></div>
		</svelte:element>
		{#key g.v2[0]}
			[e350{path}]<div data-l="e350{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
			[e351{path}]<div data-l="e351{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/key}
	{/key}
{/if}
[e355{path}]<div data-l="e355{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
	{#each g.v3 as k1 (k1)}
		[e352{path}.{k1}]<div data-l="e352{path}.{k1}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start} inert></div>
	{/each}
	<hr />
	{#key g.v2[0]}
		[e353{path}]<div data-l="e353{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e354{path}]<div data-l="e354{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v3)}></div>
	{/key}
</div>
[e359{path}]<div data-l="e359{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start}>
	<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e358{path}" transition:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}>[e358{path}]
		[e356{path}]<div data-l="e356{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v2)}></div>
		[e357{path}]<div data-l="e357{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d3_5)}></div>
	</svelte:element>
</div>
{#each g.v3 as k1 (k1)}
	<D3 {g} path="{path}.{k1}" />
{/each}
<hr />
<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e368{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e368{path}]
	{#snippet s4()}
		[e364{path}]<div data-l="e364{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/snippet}
	{#snippet s5()}
		[e365{path}]<div data-l="e365{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/snippet}
	{@render [null, s4, s5][g.v4[0] ?? 0]?.()}
	{#snippet s6()}
		[e366{path}]<div data-l="e366{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e367{path}]<div data-l="e367{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/snippet}
	{@render s6()}
</svelte:element>
