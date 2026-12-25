<script>
	import { event, f0, f1, f2 } from './trace.js';

	let v0 = $state.raw(false);
	let v1 = $state.raw(true);
	let v2 = $state.raw(f0);
	let v3 = $state.raw(f1);
	let v4 = $state.raw(f2);


</script>

<button onclick={() => { v0 = true; v1 = false; }}>set</button>
<button onclick={() => { v0 = false; v1 = true; }}>set</button>
<button onclick={() => { v1 = false; }}>set</button>

<output>
	{#if v1}
		<div id="e1" transition:v2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e2" out:v3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e3" out:v4 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
	{#if v0}
		<div id="e4" transition:v2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e5" in:v3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e6" in:v4 out:v2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
</output>
