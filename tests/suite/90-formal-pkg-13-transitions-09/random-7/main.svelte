<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
	const D3 = $derived([null, C1, C2][g.v5[0] ?? 0]);
	const D7 = $derived([null, C5, C6][g.v5[0] ?? 0]);
	const D10 = $derived([null, C8, C9][g.v5[0] ?? 0]);
	const D13 = $derived([null, C11, C12][g.v5[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	[e419{path}]<div data-l="e419{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start}>
		<D3 {g} path="{path}" />
		{#if g.v0[0] === 1}
			[e418{path}]<div data-l="e418{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
		{:else}
			[e417{path}]<div data-l="e417{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
		{/if}
	</div>
{/if}
<C4 {g} path="{path}" />
{#key g.v2[0]}
	{#each g.v3 as k1 (k1)}
		[e421{path}.{k1}]<div data-l="e421{path}.{k1}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d0_0)}></div>
		[e422{path}.{k1}]<div data-l="e422{path}.{k1}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v2)}></div>
	{/each}
	<hr />
{/key}
{#each g.v3 as k1 (k1)}
	<D7 {g} path="{path}.{k1}" />
{/each}
<hr />
<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e434{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e434{path}]
	<D10 {g} path="{path}" />
	<D13 {g} path="{path}" />
</svelte:element>
