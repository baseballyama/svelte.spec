<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e353{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e354{path}"></div>
