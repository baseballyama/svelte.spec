<script>
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
	const D7 = $derived([null, C5, C6][g.v5[0] ?? 0]);
</script>

<D7 {g} path="{path}" />
