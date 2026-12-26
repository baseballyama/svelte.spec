<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

{#snippet s10()}
	<div data-l="e214{path}"></div>
	<div data-l="e215{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
{/snippet}
{#snippet s11()}
	<div data-l="e216{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e217{path}"></div>
{/snippet}
{@render [null, s10, s11][g.v4[0] ?? 0]?.()}
