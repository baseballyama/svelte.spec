<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e399{path}]<div data-l="e399{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} inert></div>
