<svelte:options runes />

<script>
	import { onMount, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 86);
	say(19, p + vars[1]);
	onMount(() => {
		called('onMount', 22);
		say(20, 6);
		get(21, 'a');
	});
</script>

{3};
