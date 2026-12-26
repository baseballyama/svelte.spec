<svelte:options customRenderer="./a.js" />
<script>
	import C0 from './C0.svelte';
	import { state } from './state.svelte.js';
</script>
<C0 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} />
