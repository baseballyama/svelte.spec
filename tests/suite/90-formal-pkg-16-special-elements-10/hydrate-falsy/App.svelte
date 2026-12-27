<script>
	import { run, act } from './run.js';
	import { v, refs } from './values.svelte.js';
	run.start();
</script>

<svelte:element this={v.t} use:act={'a1'} bind:this={refs.r1}>{v.a}</svelte:element><svelte:element this={v.w} use:act={'a2'} bind:this={refs.r2}>{v.a}</svelte:element><svelte:element this={v.x} use:act={'a3'} bind:this={refs.r3}>{v.a}</svelte:element>
