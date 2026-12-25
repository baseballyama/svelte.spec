<script>
	import Cus from './Cus.svelte';
	import Dom from './Dom.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
</script>
<div><Cus --a={v} --b="1" p={v}><Dom --c={w} p="d" /></Cus></div>{#if w}<Cus --a={w} />{/if}<Dom --a={v} p={w}><Cus --g={v}><Cus --h={v} /></Cus></Dom>
