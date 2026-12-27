<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, say } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('a', 46);
	$effect(() => {
		called('$effect', 30);
		say(29, vars[1]);
	});
</script>

t31;
