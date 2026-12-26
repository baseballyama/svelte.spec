<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e228{path}]<div data-l="e228{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
[e229{path}]<div data-l="e229{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
