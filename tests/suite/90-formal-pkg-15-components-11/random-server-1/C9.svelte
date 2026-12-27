<svelte:options runes />

<script>
	import { onMount, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('w1', 51);
	setContext('w1', 74);
	say(18, vars[0]);
	onMount(() => {
		called('onMount', 20);
		get(19, 'w1');
	});
	get(21, 'a');
</script>

t22;
