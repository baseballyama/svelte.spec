<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 3);
	setContext('a', 79);
	$effect(() => {
		called('$effect', 21);
		say(20, p + vars[0]);
	});
	$effect(() => {
		called('$effect', 23);
		say(22, vars[0]);
	});
	onDestroy(() => {
		called('onDestroy', 25);
		get(24, 'b');
	});
</script>

{vars[0]};
