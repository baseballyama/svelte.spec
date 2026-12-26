<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e293{path}]<div data-l="e293{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v1)}></div>
