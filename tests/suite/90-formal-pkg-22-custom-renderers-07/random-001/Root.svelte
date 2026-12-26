<svelte:options customRenderer="./z.js" />
<script>
	import C0 from './C0.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	import { caught } from './record.js';
	import { oops } from './record.js';
	import { state } from './state.svelte.js';
</script>
{#if state.c}<C0 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} />{:else}{#if state.b}f9<C2 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f}>n7{state.t}</C2>{#if state.b}{oops(state.e, 'e')}{state.t}{state.t}{/if}{/if}<C3 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} />{state.t}{/if}<C5 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} /><svelte:boundary onerror={caught}><section>{state.t}</section>{#snippet failed(error)}failed {error.message}{state.t}{state.t}{/snippet}</svelte:boundary>
