<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e349{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
