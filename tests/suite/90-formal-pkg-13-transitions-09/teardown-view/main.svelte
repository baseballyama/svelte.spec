<script>
	import Teardown from './Teardown.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
</script>

<i>{g.d0_1}</i>
{#if g.v0[0] === 1}
	[e252{path}]<div data-l="e252{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v0)}>
		[e250{path}]<div data-l="e250{path}" {@attach (node) => () => g.teardown(node.dataset.l, g.v1)}></div>
		[e251{path}]<div data-l="e251{path}" {@attach (node) => () => g.teardown(node.dataset.l, g.d0_1)}></div>
	</div>
	<Teardown by="onDestroy" teardown={() => g.teardown(`e253${path}`, g.d1_2)} />
	[e253{path}]<div data-l="e253{path}"></div>
	<Teardown by="effect" teardown={() => g.teardown(`e254${path}`, g.d0_2)} />
	[e254{path}]<div data-l="e254{path}"></div>
{/if}
{#if g.v0[0] === 1}
	[e255{path}]<div data-l="e255{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d0_1)}></div>
	[e256{path}]<div data-l="e256{path}" {@attach (node) => () => g.teardown(node.dataset.l, g.d1_2)}></div>
	{#if g.v2[0] === 1}
		[e257{path}]<div data-l="e257{path}" out:t|global={{ i: 0, dur: 32 }} data-d="32" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v2)}></div>
		[e258{path}]<div data-l="e258{path}" {@attach (node) => () => g.teardown(node.dataset.l, g.d2_0)}></div>
	{/if}
{/if}
{#if g.v0[0] === 1}
	[e259{path}]<div data-l="e259{path}" {@attach (node) => () => g.teardown(node.dataset.l, g.d0_1_2)}></div>
{/if}
{#each g.v3 as k1 (k1)}
	[e260{path}.{k1}]<div data-l="e260{path}.{k1}" out:t={{ i: 0, dur: {1:64}[k1] ?? 128 }} data-d="{{1:64}[k1] ?? 128}" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v3)}></div>
	[e261{path}.{k1}]<div data-l="e261{path}.{k1}" {@attach (node) => () => g.teardown(node.dataset.l, g.d3_1)}></div>
{/each}
<hr />
<svelte:element this={[null, 'section', 'article', 'main'][g.v0[0] ?? 0]} data-l="e262{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d0_1)}>[e262{path}]</svelte:element>
