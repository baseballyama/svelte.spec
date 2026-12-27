<svelte:options runes />

<script>
	import { get } from './run.js';
	let { p } = $props();
	get(12, 'a');
	get(13, 'b');
	get(14, 'c');
</script>

t15;{p};
