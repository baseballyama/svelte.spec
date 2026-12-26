<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e413{path}]<div data-l="e413{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v5)}></div>
[e414{path}]<div data-l="e414{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} inert></div>
