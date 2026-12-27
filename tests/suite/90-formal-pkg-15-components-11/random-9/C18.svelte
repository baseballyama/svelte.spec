<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	let { p } = $props();
	setContext('a', 66);
	get(62, 'a');
	export function x() {
		return 3;
	}
</script>

{p};t63;
