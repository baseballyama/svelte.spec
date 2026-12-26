<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e362{path}]<div data-l="e362{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d0_0)}></div>
[e363{path}]<div data-l="e363{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start} inert></div>
