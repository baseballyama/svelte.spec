<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e92{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e93{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{#key g.v0[0]}
	<div data-l="e94{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e95{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/key}
