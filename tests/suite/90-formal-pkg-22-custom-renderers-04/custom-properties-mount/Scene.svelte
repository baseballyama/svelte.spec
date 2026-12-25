<svelte:options customRenderer="./b.js" />
<script>
	import Same from './Same.svelte';
	import Dom from './Dom.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
</script>
<box><Dom --a={v}><Same --b={v}>{v}</Same></Dom></box><Same --c={v} p={v} />
<style>box { x: y }</style>
