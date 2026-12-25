<script>
	import { event, event_both, f0, f1, f2, f3, f4 } from './trace.js';

	let v0 = $state.raw(false);
</script>

<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>

<output>
	{#if v0}
		<div id="e5" transition:f4 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		<div id="e1" transition:f0 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		<div id="e2" in:f1 out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e3" transition:f2 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		<div id="e4" transition:f3 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		<div id="e6" in:f4 out:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
</output>
