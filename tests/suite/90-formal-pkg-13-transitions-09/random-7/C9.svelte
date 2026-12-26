<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e428{path}]<div data-l="e428{path}"></div>
[e429{path}]<div data-l="e429{path}" transition:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
