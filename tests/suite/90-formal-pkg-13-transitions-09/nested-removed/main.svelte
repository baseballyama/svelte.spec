<script>
	import C2 from './C2.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
	const D3 = $derived([null, C2][g.v1[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	[e232{path}]<div data-l="e232{path}" transition:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
	{#if g.v1[0] === 1}
		[e233{path}]<div data-l="e233{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e234{path}]<div data-l="e234{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
	{#each g.v2 as k1 (k1)}
		[e235{path}.{k1}]<div data-l="e235{path}.{k1}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{#if g.v1[0] === 1}
			[e236{path}.{k1}]<div data-l="e236{path}.{k1}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
		{/if}
	{/each}
	<hr />
	<svelte:element this={[null, 'section', 'article', 'main'][g.v3[0] ?? 0]} data-l="e238{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e238{path}]
		[e237{path}]<div data-l="e237{path}" out:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	</svelte:element>
	{#snippet s1()}
		[e239{path}]<div data-l="e239{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/snippet}
	{@render [null, s1][g.v1[0] ?? 0]?.()}
{/if}
{#key g.v0[0]}
	[e240{path}]<div data-l="e240{path}" transition:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
	<D3 {g} path="{path}" />
{/key}
