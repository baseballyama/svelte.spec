<svelte:options runes />

<script>
	import { onDestroy, onMount, unmount } from 'svelte';
	import { called, caught, get, pick, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f3 as F3 } from './functions.svelte.js';
	import C2 from './C2.svelte';
	let { p } = $props();
	let o36 = $state.raw(pick(36, () => [F3, F3, F3, F3]));
	onDestroy(() => {
		called('onDestroy', 4);
		caught(2, () => unmount(C2));
		say(3, p + vars[1]);
	});
	$effect(() => {
		called('$effect', 6);
		say(5, 3);
	});
	onMount(() => {
		called('onMount', 9);
		get(7, 'b');
		say(8, p);
	});
	onDestroy(() => {
		called('onDestroy', 11);
		say(10, p);
	});
</script>

<o36.C p={8} />t37;
