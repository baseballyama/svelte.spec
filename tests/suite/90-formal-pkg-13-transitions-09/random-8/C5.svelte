<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

{#if g.v0[0] === 1}
	[e440{path}]<div data-l="e440{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v2)}></div>
	[e441{path}]<div data-l="e441{path}"></div>
{:else}
	[e438{path}]<div data-l="e438{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	[e439{path}]<div data-l="e439{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
{/if}
