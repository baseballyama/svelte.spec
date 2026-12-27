<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('a', 7);
	setContext('b', 58);
	get(16, 'a');
	$effect(() => {
		called('$effect', 19);
		say(17, 6);
		get(18, 'a');
	});
</script>

{vars[1]};{2};
