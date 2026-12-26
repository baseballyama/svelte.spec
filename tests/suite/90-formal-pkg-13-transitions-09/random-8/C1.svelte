<script>
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
	const D4 = $derived([null, C2, C3][g.v5[0] ?? 0]);
</script>

<D4 {g} path="{path}" />
