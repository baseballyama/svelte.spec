<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e333{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e334{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
