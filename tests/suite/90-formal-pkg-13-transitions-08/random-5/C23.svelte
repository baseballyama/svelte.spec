<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e351{path}"></div>
<div data-l="e352{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
