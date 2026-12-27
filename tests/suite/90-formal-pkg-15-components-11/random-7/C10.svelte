<svelte:options runes />

<script>
	import { onMount } from 'svelte';
	import { called, get, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f11 as F11, f13 as F13 } from './functions.svelte.js';
	let { p } = $props();
	$effect(() => {
		called('$effect', 32);
		get(31, 'a');
	});
	onMount(() => {
		called('onMount', 34);
		say(33, vars[0]);
	});
	get(35, 'w30');
	get(36, 'w30');
	export function x() {
		return 3;
	}
</script>

<div><F11 p={vars[1]} /></div><F13 p={p + vars[0]} bind:this={refs[52]} />
