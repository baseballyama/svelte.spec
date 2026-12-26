<script>
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
	const D3 = $derived([null, C2][g.v1[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	[e142{path}]<div data-l="e142{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}>
		[e141{path}]<div data-l="e141{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	</div>
	{#snippet s1()}
		[e143{path}]<div data-l="e143{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		<D3 {g} path="{path}" />
	{/snippet}
	{@render [null, s1][g.v1[0] ?? 0]?.()}
	<C4 {g} path="{path}" />
	{#key g.v1[0]}
		[e150{path}]<div data-l="e150{path}" transition:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
		[e151{path}]<div data-l="e151{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/key}
	{#each g.v1 as k1 (k1)}
		[e152{path}.{k1}]<div data-l="e152{path}.{k1}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
		[e153{path}.{k1}]<div data-l="e153{path}.{k1}" out:t|global={{ i: 0, dur: 128 }} in:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/each}
	<hr />
	{#if g.v1[0] === 1}
		[e154{path}]<div data-l="e154{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
		{#snippet s5()}
			[e155{path}]<div data-l="e155{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
			{#if g.v1[0] === 1}
				[e156{path}]<div data-l="e156{path}" out:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
				[e157{path}]<div data-l="e157{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
			{/if}
		{/snippet}
		{@render [null, s5][g.v1[0] ?? 0]?.()}
	{/if}
{/if}
{#if g.v2[0] === 1}
	{#if g.v3[0] === 1}
		[e158{path}]<div data-l="e158{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
	<svelte:element this={[null, 'section', 'article', 'main'][g.v4[0] ?? 0]} data-l="e160{path}">[e160{path}]
		{#each g.v5 as k1 (k1)}
			[e159{path}.{k1}]<div data-l="e159{path}.{k1}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/each}
		<hr />
	</svelte:element>
{/if}
