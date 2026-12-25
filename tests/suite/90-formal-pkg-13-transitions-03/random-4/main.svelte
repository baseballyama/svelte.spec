<script>
	import { event, f0, f1, f2 } from './trace.js';

	let v0 = $state.raw(false);
	let v1 = $state.raw(true);
	let v2 = $state.raw([1,2]);
	let v3 = $state.raw(f0);
	let v4 = $state.raw(f1);
	let v5 = $state.raw(undefined);
	let v6 = $state.raw(1);
	const d0 = $derived(v6 + 1);

</script>

<button onclick={() => { v0 = true; v1 = false; v2 = []; v5 = 2; }}>set</button>
<button onclick={() => { v2 = [2,3]; v4 = f2; }}>set</button>
<button onclick={() => { v2 = [2]; v5 = 1; }}>set</button>
<button onclick={() => { v1 = true; v2 = [2]; v4 = f0; v5 = null; }}>set</button>
<button onclick={() => { v0 = false; v2 = [1,2]; v6 = 2; }}>set</button>
<button onclick={() => { v0 = true; v6 = 0; }}>set</button>
<button onclick={() => { v2 = [1,2,3]; v5 = 0; }}>set</button>
<button onclick={() => { v0 = false; v1 = false; v4 = f0; }}>set</button>
<button onclick={() => { v1 = true; v2 = [2,3]; v3 = f2; v5 = 2; }}>set</button>

<output>
	{#if v0}
		<div id="e2" in:v3|global out:v3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		{#if v1}
			<div id="e4" in:v4={v6} out:v4 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
			{#each v2 as k5 (k5)}
				<div id={`e6-${k5}`} in:v4={v5} out:v4|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
			{/each}
		{/if}
	{/if}
	<div id="e7" out:v4={v5} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{#if v1}
		<div id="e9" transition:v3={v5} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
</output>
