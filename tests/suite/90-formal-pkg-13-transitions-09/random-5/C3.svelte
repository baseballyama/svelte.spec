<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e379{path}]<div data-l="e379{path}" transition:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert {@attach (node) => () => g.teardown(node.dataset.l, g.v1)}></div>
