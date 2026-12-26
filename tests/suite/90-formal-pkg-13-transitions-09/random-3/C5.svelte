<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e330{path}]<div data-l="e330{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
[e331{path}]<div data-l="e331{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start}></div>
