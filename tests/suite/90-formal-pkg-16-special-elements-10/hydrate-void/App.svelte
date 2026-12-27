<script>
	import { run, act, att } from './run.js';
	import { v, refs } from './values.svelte.js';
	run.start();
</script>

<div><svelte:element this={v.t} type="text" title={v.a} use:act={'a1'} bind:this={refs.r1} {@attach att('t1')}></svelte:element></div><svelte:element this={v.u} id={v.a} bind:this={refs.r2} use:act={'a2'}></svelte:element>
