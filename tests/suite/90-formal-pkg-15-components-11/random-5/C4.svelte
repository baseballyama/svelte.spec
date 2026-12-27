<svelte:options runes />

<script>
	import { refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f5 as F5 } from './functions.svelte.js';
	let { p } = $props();
	say(4, p);
</script>

<F5 p={p + vars[0]} bind:this={refs[10]} />
