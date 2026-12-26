<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e203{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
