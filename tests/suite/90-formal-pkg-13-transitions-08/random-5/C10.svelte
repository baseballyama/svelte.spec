<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e332{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
