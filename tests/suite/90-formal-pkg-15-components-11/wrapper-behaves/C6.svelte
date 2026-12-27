<svelte:options runes />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { called, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	say(10, p);
	onMount(() => {
		called('onMount', 12);
		say(11, p);
	});
	$effect(() => {
		called('$effect', 14);
		say(13, p);
	});
	onDestroy(() => {
		called('onDestroy', 16);
		say(15, p);
	});
	export function x() {
		return p + vars[1];
	}
</script>

t17;{p + vars[1]};
