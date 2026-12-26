<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e338{path}]<div data-l="e338{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
[e339{path}]<div data-l="e339{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
