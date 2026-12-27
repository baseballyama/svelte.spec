<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('b', 62);
	setContext('b', 1);
	get(1, 'a');
	$effect(() => {
		called('$effect', 3);
		say(2, p);
	});
</script>

t4;{vars[1]};
