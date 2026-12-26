<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e120{path}]<div data-l="e120{path}">
	[e119{path}]<div data-l="e119{path}" in:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e118{path}]<div data-l="e118{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	</div>
</div>
{#if g.v6[0] === 1}
	[e121{path}]<div data-l="e121{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	[e122{path}]<div data-l="e122{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
{/if}
{#each g.v6 as k1 (k1)}
	[e123{path}.{k1}]<div data-l="e123{path}.{k1}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
{/each}
<hr />
{#key g.v6[0]}
	{#snippet s13()}
		[e124{path}]<div data-l="e124{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/snippet}
	{@render [null, s13][g.v6[0] ?? 0]?.()}
{/key}
