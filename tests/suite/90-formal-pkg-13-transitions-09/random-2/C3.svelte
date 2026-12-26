<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e318{path}]<div data-l="e318{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d5_1)}></div>
