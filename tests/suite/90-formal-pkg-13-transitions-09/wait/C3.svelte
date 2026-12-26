<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e44{path}]<div data-l="e44{path}">
	[e43{path}]<div data-l="e43{path}"></div>
</div>
[e45{path}]<div data-l="e45{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
[e47{path}]<div data-l="e47{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
	[e46{path}]<div data-l="e46{path}"></div>
</div>
[e48{path}]<div data-l="e48{path}" in:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
