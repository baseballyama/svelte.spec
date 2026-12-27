<svelte:options runes />

<script>
	import { get } from './run.js';
	let { p } = $props();
	get(33, 'k');
	get(34, 'given');
</script>

t35;{p};
