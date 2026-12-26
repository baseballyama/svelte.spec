<svelte:options customRenderer="./a.js" />
<script>
	import C1 from './C1.svelte';
	import { state } from './state.svelte.js';
</script>
r9{#each state.l as i (i)}<div>{#each state.k as j (j)}u0{/each}{#each state.k as j (j)}{j}{i}{/each}</div>{i}<div><C1 {i} /></div>{/each}
