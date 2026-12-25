<svelte:options customRenderer="./a.js" />
<script>
	import Same from './Same.svelte';
	import Other from './Other.svelte';
	import Dom from './Dom.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
</script>
<Other --a={v} p={v}><b>{v}</b></Other><Dom --a={v} --b="2" p={w}><Same --c={w} p="s" /></Dom><Same --d={w}><Other --e={v} /></Same>
