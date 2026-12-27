<script>
	import { run, act } from './run.js';
	import { v, refs } from './values.svelte.js';
	run.start();
</script>

<svelte:element this={v.t} title="static" {...v.o} data-y={v.a} use:act={'a1'} bind:this={refs.r1}>{v.a}</svelte:element>
