<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e113{path}]<div data-l="e113{path}">
	[e112{path}]<div data-l="e112{path}" in:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e111{path}]<div data-l="e111{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	</div>
</div>
{#if g.v6[0] === 1}
	[e114{path}]<div data-l="e114{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	[e115{path}]<div data-l="e115{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
{/if}
{#each g.v6 as k1 (k1)}
	[e116{path}.{k1}]<div data-l="e116{path}.{k1}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
{/each}
<hr />
{#key g.v6[0]}
	{#snippet s11()}
		[e117{path}]<div data-l="e117{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/snippet}
	{@render [null, s11][g.v6[0] ?? 0]?.()}
{/key}
