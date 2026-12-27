<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('w15', 5);
	get(19, 'b');
	get(20, 'a');
	export function x() {
		return p + vars[1];
	}
</script>

{4};t21;t22;
