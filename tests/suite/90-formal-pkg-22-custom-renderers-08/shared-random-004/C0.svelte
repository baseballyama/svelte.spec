<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import { state } from './state.svelte.js';
</script>
u3<C1 /><div>{#each state.l as i (i)}{#each state.k as j (j)}p2h1s0{/each}<C2 {i} />{/each}<div>{state.s}<C3 />{#each state.l as i (i)}{state.s}w0{/each}</div></div>
