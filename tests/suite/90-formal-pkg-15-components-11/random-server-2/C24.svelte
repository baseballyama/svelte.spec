<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 69);
	setContext('a', 79);
	say(79, p + vars[0]);
	get(80, 'a');
	get(81, 'a');
</script>

{p};
