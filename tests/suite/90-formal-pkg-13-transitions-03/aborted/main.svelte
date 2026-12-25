<script>
	import { event, f0, f1 } from './trace.js';

	let v0 = $state.raw(false);
	let v1 = $state.raw(false);
	let v2 = $state.raw(false);
	let v3 = $state.raw(f0);
	let v4 = $state.raw(f1);


</script>

<button onclick={() => { v0 = true; v1 = true; v2 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; v1 = false; v2 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:v3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		{#if v1}
			<div id="e2" in:v4|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		{/if}
		{#if v2}
			<div id="e3" transition:v4|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		{/if}
	{/if}
</output>
