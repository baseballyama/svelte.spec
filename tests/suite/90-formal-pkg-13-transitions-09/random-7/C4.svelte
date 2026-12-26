<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

{#key g.v2[0]}
	[e420{path}]<div data-l="e420{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} inert></div>
{/key}
