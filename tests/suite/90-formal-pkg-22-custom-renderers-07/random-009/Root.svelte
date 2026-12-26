<script>
	import C0 from './C0.svelte';
	import { oops } from './record.js';
	import { state } from './state.svelte.js';
</script>
{#each state.l as i (i)}{i}<section>{#each state.l as i (i)}{i}{state.s}{oops(state.e, 'e')}{state.t}{/each}<C0 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} />x6</section>{state.s}{/each}
