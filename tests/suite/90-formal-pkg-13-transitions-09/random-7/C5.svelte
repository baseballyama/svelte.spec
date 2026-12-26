<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e423{path}]<div data-l="e423{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start}></div>
[e424{path}]<div data-l="e424{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start} inert></div>
