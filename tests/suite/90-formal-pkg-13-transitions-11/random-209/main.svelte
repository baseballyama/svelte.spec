<script>
	import { event, f0, f1, f2 } from './trace.js';

	let v0 = $state.raw(false);
	let v1 = $state.raw(true);
	let v2 = $state.raw([1,2]);
</script>

<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v2 = [3,1,2]; v1 = false; }}>set</button>
<button onclick={() => { v0 = false; v1 = true; }}>set</button>
<button onclick={() => { v2 = [1]; }}>set</button>
<button onclick={() => { v2 = [1]; v1 = false; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v2 = [1]; v1 = true; }}>set</button>
<button onclick={() => { v1 = false; }}>set</button>
<button onclick={() => { v1 = true; }}>set</button>

<output>
	{#if v0}
		<div id="e2" in:f2|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e3" out:f0|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}>
			{#if v1}
				<div id="e5" in:f2|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
				<div id="e6" in:f1|global out:f1|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
			{/if}
		</div>
	{/if}
	{#each v2 as k7 (k7)}
		<div id={`e8-${k7}`} out:f1|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/each}
</output>
