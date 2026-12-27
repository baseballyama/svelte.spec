<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('a', 88);
	$effect(() => {
		called('$effect', 74);
		say(73, vars[0]);
	});
	$effect(() => {
		called('$effect', 76);
		say(75, vars[0]);
	});
	get(77, 'b');
</script>

t78;t79;
