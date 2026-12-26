<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e329{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e330{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
