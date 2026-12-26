<script>
	import Cell from './Cell.svelte';
	import { makeLog } from './log.js';

	const s = $state({ 1: {}, 2: {}, 3: {}, inst: {} });
	const r = { cell: {} };
	const c = $state({"sel":[],"lists":[[1,2],[7,8]]});
	const { log, call, entries } = makeLog();
	export const ctx = { s, r, c, log, call, entries };
</script>

{#each c.lists[0] as x0, i0 (x0)}
	{#each c.lists[1] as x1, i1 (x1)}
		<p class="b" bind:this={s[x0][i1]}>{x1}</p>
	{/each}
	<Cell {ctx} bind:this={s.inst[i0]}>
		<p class="b" bind:this={r.cell[i0]}>{x0}</p>
	</Cell>
{/each}
