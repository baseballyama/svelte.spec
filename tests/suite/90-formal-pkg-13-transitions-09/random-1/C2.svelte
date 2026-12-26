<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

{#snippet s3()}
	[e286{path}]<div data-l="e286{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v3)}></div>
{/snippet}
{@render s3()}
<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e289{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}>[e289{path}]
	[e287{path}]<div data-l="e287{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	[e288{path}]<div data-l="e288{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d0_2)}></div>
</svelte:element>
