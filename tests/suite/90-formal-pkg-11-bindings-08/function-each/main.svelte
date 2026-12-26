<script>
	import { makeLog } from './log.js';

	const s = $state({});
	const r = { els: {}, last: {}, never: {} };
	const c = $state({"sel":[],"lists":[[1,2,3]]});
	const { log, call, entries } = makeLog();
	export const ctx = { s, r, c, log, call, entries };
</script>

{#each c.lists[0] as x0, i0 (x0)}
	<p class="b" bind:this={() => r.els[i0], (v) => { call('index', v); r.els[i0] = v; }}>{x0}</p>
	<p class="b" bind:this={() => r.never[i0], (v) => { call('reads another place', v); r.last[i0] = v; }}>{x0}</p>
{/each}
