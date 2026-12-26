<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e247{path}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
