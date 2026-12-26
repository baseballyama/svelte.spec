<svelte:options customRenderer="./a.js" />
<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import { caught } from './record.js';
	import { state } from './state.svelte.js';
</script>
<C0 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} /><svelte:boundary onerror={caught}><svelte:boundary>{state.s}<C1 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f}>{state.s}{state.t}{state.t}</C1><C2 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} /></svelte:boundary><C3 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f}>u1{state.s}h8</C3><svelte:boundary><C4 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} />{#snippet failed(error)}failed {error.message}{state.s}i6{state.s}{/snippet}</svelte:boundary></svelte:boundary>{#each state.l as i (i)}{i}{state.s}{#each state.l as i (i)}{i}{state.s}{/each}{/each}
