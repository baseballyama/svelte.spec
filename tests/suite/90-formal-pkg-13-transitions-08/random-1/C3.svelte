<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e204{path}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e205{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
