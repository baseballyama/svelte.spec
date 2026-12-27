<svelte:options runes />

<script>
	import { onMount } from 'svelte';
	import { called, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f3 as F3 } from './functions.svelte.js';
	let { p } = $props();
	say(1, p);
	onMount(() => {
		called('onMount', 3);
		say(2, vars[1]);
	});
</script>

t4;{vars[0]};<div><F3 p={p} /></div>
