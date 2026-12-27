<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('b', 89);
	get(29, 'b');
	export function x() {
		return p;
	}
</script>

{p + vars[0]};t30;t31;
