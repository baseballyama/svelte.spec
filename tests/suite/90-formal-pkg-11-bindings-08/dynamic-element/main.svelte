<script>
	import { makeLog } from './log.js';

	const s = $state({ el: undefined, keyed: undefined });
	const r = { inner: undefined, el: undefined };
	const c = $state({"sel":[0,null,0],"lists":[]});
	const { log, call, entries } = makeLog();
	export const ctx = { s, r, c, log, call, entries };
</script>

<svelte:element this={c.sel[0] === null ? null : ["div","section","main"][c.sel[0]]} class="b" bind:this={s.el}>
	<p class="b" bind:this={r.inner}></p>
</svelte:element>
<svelte:element this={c.sel[1] === null ? null : ["div","section","main"][c.sel[1]]} class="b" bind:this={() => r.el, (v) => { call('fn', v); r.el = v; }}></svelte:element>
{#key c.sel[2]}
	<p class="b" bind:this={s.keyed}></p>
{/key}
