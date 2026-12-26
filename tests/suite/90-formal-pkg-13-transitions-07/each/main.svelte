<script>
	import { event, event_both, f0, f1 } from './trace.js';

	let v0 = $state.raw([1,2]);
</script>

<button onclick={() => { v0 = [2,3]; }}>set</button>
<button onclick={() => { v0 = [3,1]; }}>set</button>
<button onclick={() => { v0 = []; }}>set</button>
<button onclick={() => { v0 = [2,1,3]; }}>set</button>
<button onclick={() => { v0 = [1]; }}>set</button>

<output>
	{#each v0 as k1 (k1)}
		<div id={`e1-${k1}`} transition:f1 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
		<div id={`e2-${k1}`} in:f0 out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/each}
</output>
