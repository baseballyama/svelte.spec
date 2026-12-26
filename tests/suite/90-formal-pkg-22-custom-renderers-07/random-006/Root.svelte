<script>
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import { oops } from './record.js';
	import { state } from './state.svelte.js';
</script>
{#if state.c}<C0 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f}>{state.s}{oops(state.e, 'e')}</C0><section><C1 s={state.s} t={state.t} b={state.b} c={state.c} l={state.l} e={state.e} f={state.f} /><div>y7i3e4</div><div>{state.s}</div></section>{:else}{#if state.b}s3{/if}{/if}o7b1
