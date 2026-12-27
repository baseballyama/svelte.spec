<svelte:options runes />

<script>
	import { get } from './run.js';
	let { p } = $props();
	get(4, 'a');
	get(5, 'b');
	get(6, 'c');
</script>

t7;{p};
