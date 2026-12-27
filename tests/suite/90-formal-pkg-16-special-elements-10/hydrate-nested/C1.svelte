<script>
	import { act, ranEffect } from './run.js';
	import { v, refs } from './values.svelte.js';
	$effect(() => ranEffect('child'));
</script>

<svelte:element this={v.t} use:act={'incomp'} bind:this={refs.r3}></svelte:element>
