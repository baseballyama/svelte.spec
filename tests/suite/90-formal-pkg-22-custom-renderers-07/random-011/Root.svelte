<svelte:options customRenderer="./z.js" />
<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import { caught } from './record.js';
	import { state } from './state.svelte.js';
</script>
<svelte:boundary onerror={caught}><svelte:boundary onerror={caught}><C1 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f}>{state.s}</C1>{#snippet failed(error)}failed {error.message}{state.s}{/snippet}</svelte:boundary>{#if state.b}{state.t}<C2 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} />{:else}<C3 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} />{/if}{#snippet failed(error)}failed {error.message}<C0 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f}>{state.s}{state.t}</C0>{/snippet}</svelte:boundary>{#if state.c}<svelte:boundary><svelte:boundary onerror={caught}>{state.s}l4{#snippet failed(error)}failed {error.message}{state.s}{state.s}{state.s}{/snippet}</svelte:boundary><svelte:boundary>{state.s}{#snippet failed(error)}failed {error.message}{state.t}{state.t}{/snippet}</svelte:boundary></svelte:boundary>{/if}
