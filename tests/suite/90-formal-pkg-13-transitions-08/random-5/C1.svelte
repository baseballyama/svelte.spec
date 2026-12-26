<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

{#snippet s2()}
	<div data-l="e326{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/snippet}
{#snippet s3()}
	<div data-l="e327{path}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e328{path}"></div>
{/snippet}
{@render [null, s2, s3][g.v4[0] ?? 0]?.()}
