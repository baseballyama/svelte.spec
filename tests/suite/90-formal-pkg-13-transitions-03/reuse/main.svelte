<script>
	import { event, f0, f1, f2 } from './trace.js';

	let v0 = $state.raw(false);
	let v1 = $state.raw(f0);
	let v2 = $state.raw(0);
	let v3 = $state.raw(f1);


</script>

<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; v1 = f2; v2 = 1; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; v2 = 0; }}>set</button>
<button onclick={() => { v0 = true; v3 = f2; v2 = 1; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:v1={v2} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e2" transition:v3={v2} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
</output>
