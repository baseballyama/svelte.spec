<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e380{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e381{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
