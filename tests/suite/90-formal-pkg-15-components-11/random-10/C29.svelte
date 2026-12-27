<svelte:options runes />

<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 14);
	setContext('w65', 72);
	onMount(() => {
		called('onMount', 92);
		get(90, 'b');
		get(91, 'w65');
	});
	onDestroy(() => {
		called('onDestroy', 95);
		get(93, 'w65');
		say(94, p + vars[0]);
	});
	onMount(() => {
		called('onMount', 97);
		get(96, 'b');
	});
	export function x() {
		return vars[0];
	}
</script>

t98;{vars[1]};t99;
