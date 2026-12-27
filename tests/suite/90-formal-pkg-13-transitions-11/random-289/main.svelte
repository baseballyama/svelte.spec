<script>
	import { event, event_both, f0, f2, f3 } from './trace.js';

	let v0 = $state.raw(false);
	let v1 = $state.raw(true);
	let v2 = $state.raw([1,2]);
</script>

<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v2 = [2]; v1 = false; }}>set</button>
<button onclick={() => { v2 = [1]; v1 = true; }}>set</button>
<button onclick={() => { v1 = false; }}>set</button>
<button onclick={() => { v2 = [2,3]; }}>set</button>
<button onclick={() => { v2 = [1,2]; }}>set</button>
<button onclick={() => { v0 = false; v1 = true; }}>set</button>
<button onclick={() => { v2 = [2,3]; }}>set</button>
<button onclick={() => { v2 = [1]; }}>set</button>

<output>
	{#if v0}
		<div id="e2" in:f3|global out:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e3" transition:f3|global onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}>
			{#if v1}
				<div id="e5" transition:f2 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
				<div id="e6" in:f2 out:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
			{/if}
		</div>
	{/if}
	{#each v2 as k7 (k7)}
		<div id={`e8-${k7}`} out:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/each}
</output>
