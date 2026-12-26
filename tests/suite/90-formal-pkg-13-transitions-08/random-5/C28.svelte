<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

{#key g.v2[0]}
	<div data-l="e362{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e363{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
{/key}
