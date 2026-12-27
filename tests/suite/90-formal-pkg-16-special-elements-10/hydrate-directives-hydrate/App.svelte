<script>
	import { run, act, att } from './run.js';
	import { v, refs } from './values.svelte.js';
	run.start();
</script>

<svelte:element this={v.t} title={v.a} data-x="s" use:act={'a1'} {@attach att('t1')} bind:this={refs.r1} use:act={'a2'}>{v.a}<b>y</b></svelte:element>
