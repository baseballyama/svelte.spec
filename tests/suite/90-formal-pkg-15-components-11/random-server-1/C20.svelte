<svelte:options runes />

<script>
	import { onMount, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	let { p } = $props();
	setContext('b', 3);
	say(65, p);
	onMount(() => {
		called('onMount', 67);
		get(66, 'a');
	});
	export function x() {
		return 1;
	}
</script>

t68;
