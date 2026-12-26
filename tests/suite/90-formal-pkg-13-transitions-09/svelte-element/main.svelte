<script>
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
</script>

<svelte:element this={[null, 'section', 'article', 'main'][g.v0[0] ?? 0]} data-l="e269{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e269{path}]
	[e265{path}]<div data-l="e265{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	[e266{path}]<div data-l="e266{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{#if g.v1[0] === 1}
		[e267{path}]<div data-l="e267{path}" transition:t|global={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
		[e268{path}]<div data-l="e268{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
</svelte:element>
{#if g.v1[0] === 1}
	<svelte:element this={[null, 'section', 'article', 'main'][g.v0[0] ?? 0]} data-l="e270{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e270{path}]</svelte:element>
{/if}
