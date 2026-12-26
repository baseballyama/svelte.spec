<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
</script>
v7<div>{#each state.l as i (i)}<div>d4t4</div>{/each}{#each state.l as i (i)}{#each state.k as j (j)}j4{/each}{/each}</div>{state.s}
