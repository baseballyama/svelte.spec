<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 67);
	$effect(() => {
		called('$effect', 45);
		say(44, p + vars[0]);
	});
	get(46, 'a');
	onDestroy(() => {
		called('onDestroy', 48);
		get(47, 'b');
	});
</script>

{p};
