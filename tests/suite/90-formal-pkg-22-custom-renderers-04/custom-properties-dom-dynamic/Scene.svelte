<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let C = $derived(state.C);
	let D = $derived(state.D);
</script>
<div><svelte:component this={C} --a={v} p={v}><i>{v}</i></svelte:component></div><D --b={v} />
