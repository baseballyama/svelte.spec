<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e430{path}]<div data-l="e430{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert {@attach (node) => () => g.teardown(node.dataset.l, g.d6_5)}></div>
[e431{path}]<div data-l="e431{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start} inert></div>
