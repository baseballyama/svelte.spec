<script>
	import { makeLog } from './log.js';

	const s = $state({ el: undefined });
	const r = { el: undefined };
	const c = $state({"sel":[0,null,0],"lists":[]});
	const { log, call, entries } = makeLog();
	export const ctx = { s, r, c, log, call, entries };
</script>

{#if c.sel[0] !== null}
	<p class="b" bind:this={s.el}></p>
{/if}
{#if c.sel[1] !== null}
	<p class="b" bind:this={s.el}></p>
{/if}
{#if c.sel[2] !== null}
	<p class="b" bind:this={() => r.el, (v) => { call('fn', v); r.el = v; }}></p>
{/if}
