<script>
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
	const D12 = $derived([null, C10, C11][g.v5[0] ?? 0]);
</script>

<D12 {g} path="{path}" />
<div data-l="e337{path}" out:t onintrostart={g.log} onoutrostart={g.log}>
	<div data-l="e335{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e336{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
</div>
