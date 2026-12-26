<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e301{path}" out:t onintrostart={g.log} onoutrostart={g.log}>
	<div data-l="e300{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
</svelte:element>
{#key g.v2[0]}
	<div data-l="e302{path}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e303{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/key}
