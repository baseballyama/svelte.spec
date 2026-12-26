<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e331{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
