<svelte:options runes />

<script>
	import { get } from './run.js';
	let { p } = $props();
	get(29, 'a');
	get(30, 'b');
	get(31, 'c');
</script>

t32;{p};
