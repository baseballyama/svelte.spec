<svelte:options runes />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { called, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	say(1, p);
	onMount(() => {
		called('onMount', 3);
		say(2, p);
	});
	$effect(() => {
		called('$effect', 5);
		say(4, p);
	});
	onDestroy(() => {
		called('onDestroy', 7);
		say(6, p);
	});
	export function x() {
		return p + vars[1];
	}
</script>

t8;{p + vars[1]};
