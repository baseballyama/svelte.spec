<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('b', 25);
	get(44, 'b');
	$effect(() => {
		called('$effect', 46);
		say(45, vars[1]);
	});
	say(47, 3);
</script>

t48;t49;t50;
