<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e304{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e305{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
