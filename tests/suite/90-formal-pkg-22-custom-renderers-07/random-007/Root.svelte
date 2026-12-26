<svelte:options customRenderer="./z.js" />
<script>
	import C0 from './C0.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import { state } from './state.svelte.js';
</script>
<C0 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f}><div>t6</div></C0>{#if state.c}<svelte:boundary>q9{state.s}{#snippet failed(error)}failed {error.message}l0{state.s}c7{/snippet}</svelte:boundary>{#if state.b}<C2 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} /><C3 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} />{#if state.c}{state.t}{/if}{/if}{:else}{#each state.l as i (i)}{i}{#if state.b}{state.s}{/if}{/each}{/if}<C4 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} />
