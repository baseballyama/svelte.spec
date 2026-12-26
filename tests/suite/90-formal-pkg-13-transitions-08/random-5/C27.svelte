<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e361{path}" transition:t onintrostart={g.log} onoutrostart={g.log}>
	<div data-l="e359{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e360{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
</div>
