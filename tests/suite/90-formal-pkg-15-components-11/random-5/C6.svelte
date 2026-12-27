<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get, say } from './run.js';
	let { p } = $props();
	setContext('a', 88);
	get(6, 'a');
	say(7, p);
</script>

t8;t9;
