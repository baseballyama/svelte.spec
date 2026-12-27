<script>
	import { run, act, att } from './run.js';
	import { v, refs } from './values.svelte.js';
	import C1 from './C1.svelte';
	run.start();
</script>

{#if v.f}<svelte:element this={v.t} title={v.a} use:act={'a1'} {@attach att('t1')} bind:this={refs.r1} use:act={'a2'}>{v.a}</svelte:element>{/if}<C1 />
