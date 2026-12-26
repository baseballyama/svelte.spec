<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e400{path}]<div data-l="e400{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
[e401{path}]<div data-l="e401{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
