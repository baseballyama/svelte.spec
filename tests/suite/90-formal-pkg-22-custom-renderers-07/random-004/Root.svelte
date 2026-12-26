<svelte:options customRenderer="./a.js" />
<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import { state } from './state.svelte.js';
</script>
<svelte:boundary><C1 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} />{#snippet failed(error)}failed {error.message}<C0 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} />{/snippet}</svelte:boundary>{#if state.b}<C3 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} />{/if}
