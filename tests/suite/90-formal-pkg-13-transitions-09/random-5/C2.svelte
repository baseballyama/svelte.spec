<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e377{path}]<div data-l="e377{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
[e378{path}]<div data-l="e378{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
