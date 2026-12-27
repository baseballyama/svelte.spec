<svelte:options runes />

<script>
	import { onMount, setContext } from 'svelte';
	import { called, get, pick } from './run.js';
	import { vars } from './state.svelte.js';
	import { f2 as F2 } from './functions.svelte.js';
	let { p } = $props();
	let o4 = $state.raw(pick(4, () => [null, null, null, null]));
	setContext('a', 81);
	setContext('a', 0);
	onMount(() => {
		called('onMount', 2);
		get(1, 'a');
	});
	get(3, 'a');
	export function x() {
		return p + vars[0];
	}
</script>

<o4.C p={2} /><div><F2 p={vars[0]} /></div>
