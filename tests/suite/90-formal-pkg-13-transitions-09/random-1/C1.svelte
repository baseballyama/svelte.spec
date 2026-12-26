<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

{#each g.v3 as k1 (k1)}
	[e281{path}.{k1}]<div data-l="e281{path}.{k1}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start} inert></div>
	[e282{path}.{k1}]<div data-l="e282{path}.{k1}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
{/each}
<hr />
{#if g.v0[0] === 1}
	[e285{path}]<div data-l="e285{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
{:else}
	[e283{path}]<div data-l="e283{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start} inert {@attach (node) => () => g.teardown(node.dataset.l, g.d4_6)}></div>
	[e284{path}]<div data-l="e284{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
{/if}
