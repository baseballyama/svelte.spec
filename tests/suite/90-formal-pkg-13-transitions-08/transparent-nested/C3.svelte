<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<svelte:element this={[null, 'section', 'article', 'main'][g.v3[0] ?? 0]} data-l="e104{path}" transition:t onintrostart={g.log} onoutrostart={g.log}>
	<div data-l="e102{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e103{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
</svelte:element>
