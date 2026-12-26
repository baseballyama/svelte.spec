<script>
	import { event_both, f0, f1, f2, f3 } from './trace.js';

	let v0 = $state.raw(false);
	let v1 = $state.raw(false);
</script>

<button onclick={() => { v0 = true; v1 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v1 = false; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v1 = true; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:f0 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		<div id="e2" transition:f1 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		<div id="e3" transition:f3 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
	{/if}
	{#if v1}
		<div id="e4" transition:f2 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		<div id="e5" transition:f1 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
	{/if}
</output>
