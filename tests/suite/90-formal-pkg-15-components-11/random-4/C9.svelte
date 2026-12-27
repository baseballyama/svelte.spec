<svelte:options runes />

<script>
	import { mount, onDestroy, setContext } from 'svelte';
	import { called, get, host, opened, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f10 as F10, f12 as F12 } from './functions.svelte.js';
	let { p } = $props();
	setContext('b', 39);
	setContext('a', 56);
	onDestroy(() => {
		called('onDestroy', 34);
		get(32, 'a');
		say(33, p + vars[0]);
	});
	$effect(() => {
		called('$effect', 39);
		opened(38, mount(F10, { target: host(38), props: { p: 8 } }));
	});
	get(40, 'a');
	onDestroy(() => {
		called('onDestroy', 42);
		get(41, 'a');
	});
</script>

<F12 p={vars[0]} bind:this={refs[49]} />
