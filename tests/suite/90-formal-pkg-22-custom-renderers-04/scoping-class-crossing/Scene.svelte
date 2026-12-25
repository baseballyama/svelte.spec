<svelte:options customRenderer="./a.js" />
<script>
	import DomA from './DomA.svelte';
	import { state } from './state.svelte.js';
	let c = $derived(state.c);
</script>
<box class={c}></box><i></i><DomA {c}><b class={c}>{c}</b></DomA>
<style>box { x: y } b { x: y }</style>
