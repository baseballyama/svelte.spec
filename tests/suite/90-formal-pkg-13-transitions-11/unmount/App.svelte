<script>
	import { event, event_both, f0, f1, f2, f3 } from './trace.js';

	let v0 = $state.raw(true);
	let v1 = $state.raw(true);
	let v2 = $state.raw([1,2]);
</script>

<button onclick={() => { v1 = false; v2 = [2,3]; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:f2 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		<div id="e2" out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e3" transition:f1 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		<div id="e4" transition:f3 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		{#if v1}
			<div id="e5" transition:f2 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
			<div id="e6" in:f1 out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		{/if}
	{/if}
	{#each v2 as k3 (k3)}
		<div id={`e7-${k3}`} transition:f2 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		<div id={`e8-${k3}`} in:f1 out:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/each}
</output>
