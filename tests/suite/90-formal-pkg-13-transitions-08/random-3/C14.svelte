<script>
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
	const D17 = $derived([null, C15, C16][g.v5[0] ?? 0]);
</script>

<D17 {g} path="{path}" />
<div data-l="e290{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}>
	<div data-l="e288{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e289{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
</div>
