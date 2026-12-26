<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e432{path}]<div data-l="e432{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v4)}></div>
[e433{path}]<div data-l="e433{path}"></div>
