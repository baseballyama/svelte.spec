<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e415{path}]<div data-l="e415{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v2)}></div>
[e416{path}]<div data-l="e416{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start} inert></div>
