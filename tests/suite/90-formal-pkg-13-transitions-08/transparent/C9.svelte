<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e76{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e77{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{#key g.v0[0]}
	<div data-l="e78{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e79{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/key}
