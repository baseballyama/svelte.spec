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

<button onclick={() => { v1 = false; v2 = []; v0 = true; }}>set</button>
<button onclick={() => { v1 = true; v4 = f0; }}>set</button>
<button onclick={() => { v1 = false; v5 = 1; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; v1 = true; v5 = null; }}>set</button>
<button onclick={() => { v0 = false; v2 = []; }}>set</button>
<button onclick={() => { v0 = true; v1 = false; }}>set</button>
<button onclick={() => { v0 = false; v1 = true; v2 = [1,2,3]; v4 = f0; }}>set</button>
<button onclick={() => { v0 = true; v1 = false; v2 = []; v4 = f2; }}>set</button>

<output>
	{#if v0}
		<div id="e2" in:v4={d0} out:v4={d0} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		{#if v1}
			<div id="e4" in:v3|global={v6} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
			{#if v1}
				<div id="e6" in:v4={v6} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
			{/if}
		{/if}
	{/if}
	<div id="e7" in:v3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{#if v1}
		<div id="e9" in:v4={v6} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
</output>
