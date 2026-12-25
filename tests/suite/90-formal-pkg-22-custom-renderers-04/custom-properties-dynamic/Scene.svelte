<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let C = $derived(state.C);
	let D = $derived(state.D);
</script>
<svelte:component this={C} --a={v} p={v}><b>{w}</b></svelte:component><box><D --b={w} p={w} /></box><svg><x><svelte:component this={C} --c="1" /></x><D --d={v} /></svg>
