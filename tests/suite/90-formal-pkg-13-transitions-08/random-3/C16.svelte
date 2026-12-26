<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e286{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e287{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
