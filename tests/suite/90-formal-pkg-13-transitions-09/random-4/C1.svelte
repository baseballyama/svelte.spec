<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e360{path}]<div data-l="e360{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
[e361{path}]<div data-l="e361{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
