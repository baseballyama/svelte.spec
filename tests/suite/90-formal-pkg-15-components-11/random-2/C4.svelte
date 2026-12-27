<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, pick, say } from './run.js';
	let { p } = $props();
	let o18 = $state.raw(pick(18, () => [undefined, undefined, undefined, undefined]));
	setContext('a', 33);
	setContext('b', 40);
	get(10, 'b');
	$effect(() => {
		called('$effect', 12);
		say(11, p);
	});
	onDestroy(() => {
		called('onDestroy', 15);
		get(13, 'a');
		get(14, 'a');
	});
	onDestroy(() => {
		called('onDestroy', 17);
		get(16, 'a');
	});
</script>

<o18.C p={p} />{7};t19;
