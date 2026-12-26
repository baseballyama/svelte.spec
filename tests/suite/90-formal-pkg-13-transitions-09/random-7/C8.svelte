<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e427{path}]<div data-l="e427{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
