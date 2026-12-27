<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	let { p } = $props();
	setContext('b', 55);
	get(13, 'b');
	get(14, 'w7');
</script>

{p};{7};t15;
