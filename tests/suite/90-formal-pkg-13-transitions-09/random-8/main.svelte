<script>
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
	const D6 = $derived([null, C1, C5][g.v5[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	<D6 {g} path="{path}" />
{/if}
<svelte:boundary>
	{#key g.v2[0]}
		[e442{path}]<div data-l="e442{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	{/key}
</svelte:boundary>
{#each g.v3 as k1 (k1)}
	{#each g.v3 as k2 (k2)}
		[e443{path}.{k1}.{k2}]<div data-l="e443{path}.{k1}.{k2}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start} inert></div>
		[e444{path}.{k1}.{k2}]<div data-l="e444{path}.{k1}.{k2}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/each}
	<hr />
{/each}
<hr />
{#each g.v3 as k1 (k1)}
	{#each g.v3 as k2 (k2)}
		[e445{path}.{k1}.{k2}]<div data-l="e445{path}.{k1}.{k2}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/each}
	<hr />
{/each}
<hr />
<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e449{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e449{path}]
	[e448{path}]<div data-l="e448{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v2)}>
		[e446{path}]<div data-l="e446{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e447{path}]<div data-l="e447{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} inert></div>
	</div>
</svelte:element>
