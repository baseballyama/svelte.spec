<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get } from './run.js';
	import { vars } from './state.svelte.js';
	import C7 from './C7.svelte';
	setContext('b', 86);
	setContext('a', 76);
	get(17, 'b');
	onDestroy(() => {
		called('onDestroy', 19);
		get(18, 'a');
	});
	export function x() {
		return 0;
	}
</script>

<div><C7 p={vars[0]} /></div>
