<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import C35 from './C35.svelte';
	let { p } = $props();
	setContext('w14', 75);
	setContext('a', 41);
	$effect(() => {
		called('$effect', 16);
		say(15, 2);
	});
	$effect(() => {
		called('$effect', 18);
		say(17, p + vars[0]);
	});
</script>

{p + vars[0]};<C35 p={p + vars[0]} bind:this={refs[26]} />
