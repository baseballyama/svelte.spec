<script>
	import { makeLog } from './log.js';

	const s = $state({ a: { b: {} }, c: {}, d: { els: {} }, e: {} });
	const r = { a: { b: {} }, c: {} };
	const c = $state({"sel":[0,0,0],"lists":[[1,2]]});
	const { log, call, entries } = makeLog();
	export const ctx = { s, r, c, log, call, entries };
</script>

{#if c.sel[0] !== null}
	<p class="b" bind:this={s.a.b.el}></p>
	<p class="b" bind:this={r.a.b.el}></p>
{/if}
{#if c.sel[1] !== null}
	<p class="b" bind:this={s.c.el}></p>
	<p class="b" bind:this={r.c.el}></p>
{/if}
{#each c.lists[0] as x0, i0 (x0)}
	<p class="b" bind:this={s.d.els[i0]}>{x0}</p>
{/each}
{#if c.sel[2] !== null}
	<p class="b" bind:this={s.e.el}></p>
{/if}
