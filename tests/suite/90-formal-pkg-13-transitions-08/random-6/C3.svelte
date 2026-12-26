<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e378{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e379{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
