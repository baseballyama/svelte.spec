<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('b', 26);
	get(51, 'a');
	say(52, vars[1]);
	$effect(() => {
		called('$effect', 54);
		say(53, 1);
	});
	get(55, 'b');
</script>

t56;t57;t58;
