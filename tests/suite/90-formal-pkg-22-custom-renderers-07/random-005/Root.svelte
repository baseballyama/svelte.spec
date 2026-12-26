<script>
	import C0 from './C0.svelte';
	import { state } from './state.svelte.js';
</script>
{#if state.c}<C0 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} />{/if}g8
