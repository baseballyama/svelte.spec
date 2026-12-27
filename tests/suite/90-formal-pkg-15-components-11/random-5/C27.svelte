<svelte:options runes />

<script>
	import { onMount, setContext } from 'svelte';
	import { called, get } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 12);
	onMount(() => {
		called('onMount', 47);
		get(46, 'b');
	});
	export function x() {
		return p + vars[0];
	}
</script>

t48;t49;
