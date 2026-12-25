<script>
	import { a0, a2, event_both, f1 } from './trace.js';

	let v0 = $state.raw([1,2,3,4]);
</script>

<button onclick={() => { v0 = [2,1,3,4]; }}>set</button>
<button onclick={() => { v0 = [1,2,4,3]; }}>set</button>
<button onclick={() => { v0 = [5,1,2]; }}>set</button>

<output>
	{#each v0 as k1 (k1)}
		<div id={`e1-${k1}`} transition:f1 animate:a0 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
	{/each}
	{#each v0 as k2 (k2)}
		<div id={`e2-${k2}`} animate:a2></div>
	{/each}
</output>
