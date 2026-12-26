<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e371{path}]<div data-l="e371{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start} inert>
	[e369{path}]<div data-l="e369{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start}></div>
	[e370{path}]<div data-l="e370{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
</div>
{#key g.v2[0]}
	[e372{path}]<div data-l="e372{path}" transition:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	[e373{path}]<div data-l="e373{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} inert></div>
{/key}
