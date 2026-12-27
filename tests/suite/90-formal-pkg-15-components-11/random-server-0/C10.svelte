<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('w24', 13);
	say(29, p);
	say(30, p);
	onDestroy(() => {
		called('onDestroy', 33);
		say(31, 8);
		say(32, 8);
	});
</script>

{vars[1]};t34;
