<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e197{path}]<div data-l="e197{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert>
	[e196{path}]<div data-l="e196{path}" inert></div>
</div>
[e199{path}]<div data-l="e199{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
	[e198{path}]<div data-l="e198{path}" in:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
</div>
[e200{path}]<div data-l="e200{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 256 }} data-d="32 256" onintrostart={g.start} onoutrostart={g.start}></div>
