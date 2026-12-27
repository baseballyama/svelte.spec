<script>
	import { run, att } from './run.js';
	import { v, refs } from './values.svelte.js';
	run.start();
</script>

<svelte:element this={v.t} title={v.a} data-x={v.a} class={v.a} disabled={v.f} bind:this={refs.r1} {@attach att('t1')}>{v.a} end{#if v.f}<i>{v.a}</i>{:else}<u>{v.a}</u>{/if}</svelte:element>
