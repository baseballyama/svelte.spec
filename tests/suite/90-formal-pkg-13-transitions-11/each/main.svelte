<script>
	import { event, event_both, f0, f1, f2 } from './trace.js';

	let v0 = $state.raw(true);
	let v1 = $state.raw([1,2,3]);
</script>

<button onclick={() => { v1 = [2,4]; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:f0 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		{#each v1 as k2 (k2)}
			<div id={`e2-${k2}`} transition:f1 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
			<div id={`e3-${k2}`} in:f1 out:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		{/each}
	{/if}
</output>
