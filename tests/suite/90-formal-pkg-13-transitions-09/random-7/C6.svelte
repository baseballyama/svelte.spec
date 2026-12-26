<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e425{path}]<div data-l="e425{path}" transition:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
[e426{path}]<div data-l="e426{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start}></div>
