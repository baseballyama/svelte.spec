<svelte:options runes />

<script>
	import { onMount, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 69);
	setContext('b', 22);
	onMount(() => {
		called('onMount', 100);
		say(98, p + vars[0]);
		get(99, 'b');
	});
</script>

{vars[0]};
