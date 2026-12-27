<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('w35', 4);
	setContext('w35', 80);
	onDestroy(() => {
		called('onDestroy', 42);
		get(40, 'w35');
		get(41, 'a');
	});
	get(43, 'a');
	$effect(() => {
		called('$effect', 45);
		get(44, 'a');
	});
</script>

t46;{p};{vars[1]};
