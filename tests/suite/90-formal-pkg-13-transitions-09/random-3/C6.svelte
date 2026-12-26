<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e332{path}]<div data-l="e332{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} inert></div>
[e333{path}]<div data-l="e333{path}" transition:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
