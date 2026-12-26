<script>
	import C1 from './C1.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
</script>

{#if g.v0[0] === 1}
	[e221{path}]<div data-l="e221{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{#if g.v1[0] === 1}
		[e222{path}]<div data-l="e222{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e223{path}]<div data-l="e223{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e224{path}]<div data-l="e224{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 64 }} data-d="128 64" onintrostart={g.start} onoutrostart={g.start}></div>
		{#each g.v2 as k1 (k1)}
			[e225{path}.{k1}]<div data-l="e225{path}.{k1}" out:t|global={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
			[e226{path}.{k1}]<div data-l="e226{path}.{k1}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
			[e227{path}.{k1}]<div data-l="e227{path}.{k1}" in:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/each}
		<hr />
	{/if}
	{#key g.v1[0]}
		<C1 {g} path="{path}" />
	{/key}
{/if}
{#each g.v0 as k1 (k1)}
	<svelte:element this={[null, 'section', 'article', 'main'][g.v1[0] ?? 0]} data-l="e231{path}.{k1}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e231{path}.{k1}]
		{#if g.v2[0] === 1}
			[e230{path}.{k1}]<div data-l="e230{path}.{k1}" transition:t|global={{ i: 0, dur: 32 }} data-d="32" onintrostart={g.start} onoutrostart={g.start}></div>
		{/if}
	</svelte:element>
{/each}
<hr />
