<svelte:options runes />

<script>
	import { get } from './run.js';
	let { p } = $props();
	get(21, 'a');
	get(22, 'b');
	get(23, 'c');
</script>

t24;{p};
