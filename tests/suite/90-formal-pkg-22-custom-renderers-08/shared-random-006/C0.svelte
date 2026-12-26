<svelte:options customRenderer="./a.js" />
<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import { state } from './state.svelte.js';
</script>
h0<C1 />{#each state.l as i (i)}{#each state.k as j (j)}<u>x3u0</u><u>{i}{j}</u><C2 {i} {j} />{/each}{/each}
