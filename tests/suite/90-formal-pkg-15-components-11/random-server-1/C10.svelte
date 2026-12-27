<svelte:options runes />

<script>
	import { onDestroy, setContext, unmount } from 'svelte';
	import { called, caught, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	import C11 from './C11.svelte';
	let { p } = $props();
	setContext('a', 56);
	setContext('b', 75);
	say(25, vars[0]);
	onDestroy(() => {
		called('onDestroy', 28);
		get(26, 'w1');
		say(27, p + vars[0]);
	});
	$effect(() => {
		called('$effect', 32);
		caught(30, () => unmount(C11));
		get(31, 'a');
	});
</script>

{p + vars[1]};t33;t34;
