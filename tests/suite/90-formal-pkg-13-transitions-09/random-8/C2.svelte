<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e435{path}]<div data-l="e435{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v0)}></div>
[e436{path}]<div data-l="e436{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert></div>
