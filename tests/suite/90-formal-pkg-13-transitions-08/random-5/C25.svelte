<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e355{path}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e356{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
