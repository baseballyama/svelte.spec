<svelte:options runes />

<script>
	import { onMount } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	$effect(() => {
		called('$effect', 84);
		get(83, 'a');
	});
	onMount(() => {
		called('onMount', 86);
		say(85, p);
	});
	say(87, 2);
	export function x() {
		return vars[0];
	}
</script>

t88;
