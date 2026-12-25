<script>
	import { event_both, f0 } from './trace.js';

	let v0 = $state.raw([1,2,3]);
</script>

<button onclick={() => { v0 = [2,3]; }}>set</button>
<button onclick={() => { v0 = []; }}>set</button>
<button onclick={() => { v0 = [3,1,2]; }}>set</button>
<button onclick={() => { v0 = [2]; }}>set</button>
<button onclick={() => { v0 = []; }}>set</button>
<button onclick={() => { v0 = [1,2]; }}>set</button>

<output>
	{#each v0 as k1 (k1)}
		<div id={`e1-${k1}`} transition:f0 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
	{/each}
</output>
