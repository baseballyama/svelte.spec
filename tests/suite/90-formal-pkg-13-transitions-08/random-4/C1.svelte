<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<svelte:boundary>
	<div data-l="e297{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e298{path}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
</svelte:boundary>
<svelte:boundary>
	<div data-l="e299{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
</svelte:boundary>
