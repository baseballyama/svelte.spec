<svelte:options runes />

<script>
	import { refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f19 as F19 } from './functions.svelte.js';
	let { p } = $props();
	say(4, p);
</script>

<F19 p={p + vars[0]} bind:this={refs[10]} />
