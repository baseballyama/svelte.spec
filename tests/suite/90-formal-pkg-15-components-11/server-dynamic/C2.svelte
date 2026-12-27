<svelte:options runes />

<script>
	import { get } from './run.js';
	let { p } = $props();
	get(6, 'k');
</script>

t7;{p};
