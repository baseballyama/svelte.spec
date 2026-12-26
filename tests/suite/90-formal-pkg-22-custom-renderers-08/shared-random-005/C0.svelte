<svelte:options customRenderer="./a.js" />
<script>
	import C1 from './C1.svelte';
	import { state } from './state.svelte.js';
	let { i } = $props();
</script>
z4{i}<C1 {i} /><div><div>l2{i}{i}</div>{#each state.k as j (j)}{state.s}{state.s}{/each}{#each state.k as j (j)}{state.s}{/each}</div>
