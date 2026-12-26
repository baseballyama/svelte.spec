<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e50{path}]<div data-l="e50{path}">
	[e49{path}]<div data-l="e49{path}"></div>
</div>
[e51{path}]<div data-l="e51{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
[e53{path}]<div data-l="e53{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
	[e52{path}]<div data-l="e52{path}"></div>
</div>
[e54{path}]<div data-l="e54{path}" in:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
