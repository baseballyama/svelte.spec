<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f4 as F4 } from './functions.svelte.js';
	setContext('a', 78);
	onDestroy(() => {
		called('onDestroy', 4);
		say(2, vars[1]);
		get(3, 'a');
	});
	say(5, 5);
	onDestroy(() => {
		called('onDestroy', 7);
		get(6, 'b');
	});
	onDestroy(() => {
		called('onDestroy', 9);
		get(8, 'a');
	});
</script>

<F4 p={vars[1]} />
