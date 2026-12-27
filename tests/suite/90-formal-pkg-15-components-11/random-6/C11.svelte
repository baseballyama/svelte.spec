<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 62);
	setContext('b', 23);
	$effect(() => {
		called('$effect', 43);
		say(42, vars[0]);
	});
	say(44, p);
</script>

t45;
