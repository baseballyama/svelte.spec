<script>
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
	const D7 = $derived([null, C5, C6][g.v5[0] ?? 0]);
</script>

[e292{path}]<div data-l="e292{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert {@attach (node) => () => g.teardown(node.dataset.l, g.d2_4)}>
	[e290{path}]<div data-l="e290{path}" transition:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d6_2)}></div>
	[e291{path}]<div data-l="e291{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
</div>
<D7 {g} path="{path}" />
