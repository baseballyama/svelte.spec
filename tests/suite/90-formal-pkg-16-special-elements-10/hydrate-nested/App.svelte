<script>
	import { run, act, att, ranEffect } from './run.js';
	import { v, refs } from './values.svelte.js';
	import C1 from './C1.svelte';
	run.start();
	$effect(() => ranEffect('root'));
</script>

<svelte:element this={v.t} {@attach att('outer')} bind:this={refs.r1}><svelte:element this={v.u} id={v.a} use:act={'inner'} bind:this={refs.r2}>{v.a}</svelte:element><C1 /></svelte:element><svelte:element this={v.u} use:act={'second'} bind:this={refs.r4}>z</svelte:element>
