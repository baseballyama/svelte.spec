<script>
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
	const D13 = $derived([null, C11, C12][g.v5[0] ?? 0]);
</script>

<div data-l="e280{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}>
	<div data-l="e279{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
</div>
<D13 {g} path="{path}" />
