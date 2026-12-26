<script>
	import { makeLog } from './log.js';

	const s = $state({ els: {} });
	const r = { els: { 0: {}, 1: {}, 2: {}, 3: {} } };
	const c = $state({"sel":[],"lists":[[1,2,3]]});
	const { log, call, entries } = makeLog();
	export const ctx = { s, r, c, log, call, entries };
</script>

{#each c.lists[0] as x0, i0}
	<p class="b" bind:this={s.els[x0]}>{x0}</p>
	<p class="b" bind:this={r.els[i0][x0]}>{x0}</p>
{/each}
