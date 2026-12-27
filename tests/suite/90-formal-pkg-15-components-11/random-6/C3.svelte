<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f4 as F4 } from './functions.svelte.js';
	import C11 from './C11.svelte';
	let { p } = $props();
	onDestroy(() => {
		called('onDestroy', 14);
		say(13, p + vars[1]);
	});
</script>

<F4 p={p} />{p};<C11 p={vars[0]} bind:this={refs[46]} />
