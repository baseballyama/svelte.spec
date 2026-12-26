<script>
	import Child from './Child.svelte';
	import { makeLog } from './log.js';

	const s = $state({ el: undefined, inst: undefined });
	const r = { el: undefined, never: 3, other: undefined };
	const c = $state({"sel":[0],"lists":[]});
	const { log, call, entries } = makeLog();
	export const ctx = { s, r, c, log, call, entries };
</script>

{#if c.sel[0] !== null}
	<p class="b" bind:this={() => s.el, (v) => { call('place', v); s.el = v; }}></p>
	<p class="b" bind:this={() => undefined, (v) => { call('no getter', v); r.el = v; }}></p>
	<p class="b" bind:this={() => r.never, (v) => { call('no assignment', v); }}></p>
	<p class="b" bind:this={() => s.el, (v) => { call('reads another place', v); r.other = v; }}></p>
	<Child {ctx} bind:this={() => s.inst, (v) => { call('instance', v); s.inst = v; }}></Child>
{/if}
