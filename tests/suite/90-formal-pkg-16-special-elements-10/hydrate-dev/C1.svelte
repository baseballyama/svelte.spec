<script>
	import { att, ranEffect } from './run.js';
	import { v, refs } from './values.svelte.js';
	$effect(() => ranEffect('child'));
</script>

<div><svelte:element this={v.u} {@attach att('t2')} bind:this={refs.r2}>x</svelte:element></div>
