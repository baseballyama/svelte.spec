<script>
	import { event_both, f0, f1, f2, f3, f4, f5 } from './trace.js';

	let v0 = $state.raw(true);
	let v1 = $state.raw(true);
</script>

<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; v1 = false; }}>set</button>
<button onclick={() => { v1 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; v1 = false; }}>set</button>

<output>
	{#if v0}
		{#if v1}
			<div id="e1" transition:f0|global onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
			<div id="e2" transition:f1|global onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
			<div id="e3" transition:f2|global onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
			<div id="e4" transition:f3|global onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
			<div id="e5" transition:f4|global onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
			<div id="e6" transition:f5|global onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		{/if}
		<div id="e7" transition:f1 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
	{/if}
</output>
