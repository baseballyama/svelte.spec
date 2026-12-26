<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e60{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e61{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{#key g.v0[0]}
	<div data-l="e62{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e63{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/key}
