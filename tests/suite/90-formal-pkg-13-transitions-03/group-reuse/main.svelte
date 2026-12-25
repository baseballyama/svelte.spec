<script>
	import { event, f0 } from './trace.js';

	let v0 = $state.raw([1,2,3]);
	let v1 = $state.raw(f0);
	let v2 = $state.raw(0);


</script>

<button onclick={() => { v2 = 1; }}>set</button>
<button onclick={() => { v0 = [3]; }}>set</button>
<button onclick={() => { v2 = 0; v0 = [1,3]; }}>set</button>
<button onclick={() => { v0 = []; }}>set</button>

<output>
	{#each v0 as k1 (k1)}
		<div id={`e1-${k1}`} transition:v1={v2} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id={`e2-${k1}`} out:v1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/each}
</output>
