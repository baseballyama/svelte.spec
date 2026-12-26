<svelte:options customRenderer="./a.js" />
<script>
	import C0 from './C0.svelte';
	import { state } from './state.svelte.js';
</script>
{state.s}<C0 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f}><div>{state.s}</div>{#if state.c}n1{state.t}{/if}</C0>
