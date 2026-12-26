<script>
	import { event, event_both, f0, f1 } from './trace.js';

	let v0 = $state.raw(false);
</script>

<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:f0 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		<div id="e2" in:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e3" out:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e4" in:f0 out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e5" transition:f1 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
	{/if}
</output>
