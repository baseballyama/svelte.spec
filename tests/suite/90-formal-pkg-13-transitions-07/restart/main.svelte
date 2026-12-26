<script>
	import { event, f0, f1, f2, f3, f4 } from './trace.js';

	let v0 = $state.raw(false);
</script>

<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>

<output>
	{#if v0}
		<div id="e1" in:f0 out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e2" in:f1 out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e3" out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e4" in:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e5" in:f2 out:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e6" out:f3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e7" in:f4 out:f4 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
</output>
