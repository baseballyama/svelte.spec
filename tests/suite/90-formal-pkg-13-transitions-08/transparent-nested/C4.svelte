<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e105{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e106{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
