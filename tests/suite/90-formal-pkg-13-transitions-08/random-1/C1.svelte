<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e196{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e197{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
