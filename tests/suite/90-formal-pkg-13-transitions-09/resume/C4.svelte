<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e202{path}]<div data-l="e202{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert>
	[e201{path}]<div data-l="e201{path}" inert></div>
</div>
[e204{path}]<div data-l="e204{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
	[e203{path}]<div data-l="e203{path}" in:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
</div>
[e205{path}]<div data-l="e205{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 256 }} data-d="32 256" onintrostart={g.start} onoutrostart={g.start}></div>
