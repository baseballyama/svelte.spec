<script>
	import { event, f0, f1, f2 } from './trace.js';
	import E6 from './E6.svelte';

	let v0 = $state.raw(false);
	let v1 = $state.raw(true);
	let v2 = $state.raw([1,2]);
	let v3 = $state.raw(f0);
	let v4 = $state.raw(f1);
	let v5 = $state.raw(undefined);
	let v6 = $state.raw(1);
	const d0 = $derived(v6 + 1);
	const g = {
		get v0() {
			return v0;
		},
		get v1() {
			return v1;
		},
		get v2() {
			return v2;
		},
		get v3() {
			return v3;
		},
		get v4() {
			return v4;
		},
		get v5() {
			return v5;
		},
		get v6() {
			return v6;
		},
		get d0() {
			return d0;
		}
	};
</script>

<button onclick={() => { v1 = false; v2 = [1,2]; v6 = 1; v0 = true; }}>set</button>
<button onclick={() => { v0 = false; v3 = f1; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; v1 = true; v2 = [2]; v3 = f0; v5 = 0; }}>set</button>
<button onclick={() => { v0 = true; v2 = [1,2,3]; v4 = f1; v6 = 0; }}>set</button>
<button onclick={() => { v0 = false; v1 = false; v3 = f2; }}>set</button>
<button onclick={() => { v0 = true; v1 = true; v2 = [1,2,3]; v5 = null; }}>set</button>
<button onclick={() => { v0 = false; v2 = []; v4 = f0; v5 = 1; }}>set</button>
<button onclick={() => { v0 = true; v4 = f2; v6 = 0; }}>set</button>

<output>
	{#if v0}
		<div id="e2" in:v3|global={v5} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		{#if v1}
			<div id="e4" transition:v3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
			{#each v2 as k5 (k5)}
				<E6 id={`e6-${k5}`} {g} />
			{/each}
		{/if}
	{/if}
	<div id="e7" transition:v3|global={v6} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{#if v1}
		<div id="e9" out:v4 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
</output>
