<svelte:options runes />

<script>
	import { onMount, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('b', 56);
	onMount(() => {
		called('onMount', 51);
		get(49, 'b');
		get(50, 'a');
	});
	say(52, p + vars[0]);
	get(53, 'a');
	$effect(() => {
		called('$effect', 55);
		say(54, vars[1]);
	});
	export function x() {
		return 3;
	}
</script>

{vars[0]};t56;t57;
