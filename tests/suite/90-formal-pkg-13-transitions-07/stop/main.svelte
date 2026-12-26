<script>
	import { event, event_both, f0, f1, f2, f3 } from './trace.js';

	let v0 = $state.raw(true);
	let v1 = $state.raw(false);
	let v2 = $state.raw(true);
</script>

<button onclick={() => { v1 = true; }}>set</button>
<button onclick={() => { v2 = false; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; v2 = true; }}>set</button>
<button onclick={() => { v1 = false; }}>set</button>
<button onclick={() => { v1 = true; }}>set</button>
<button onclick={() => { v1 = false; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1">
			{#if v1}
				<div id="e2" transition:f0 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
				<div id="e3" transition:f1 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
				<div id="e4" in:f2 out:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
				<div id="e5" transition:f3 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
			{/if}
			{#if v2}
				<div id="e6" transition:f2 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
				<div id="e7" out:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
				<div id="e8" out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
			{/if}
		</div>
	{/if}
</output>
