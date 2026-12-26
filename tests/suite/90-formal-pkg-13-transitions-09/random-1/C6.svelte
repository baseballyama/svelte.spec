<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e294{path}]<div data-l="e294{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d0_6)}></div>
[e295{path}]<div data-l="e295{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
