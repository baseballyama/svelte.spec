<script>
	import { event, f0, f1, f2 } from './trace.js';

	let v0 = $state.raw([1,2]);
</script>

<button onclick={() => { v0 = [1,2,3,4]; }}>set</button>
<button onclick={() => { v0 = [1,3]; }}>set</button>
<button onclick={() => { v0 = []; }}>set</button>

<output>
	{#each v0 as k1 (k1)}
		<div id={`e1-${k1}`} in:f1 out:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id={`e2-${k1}`} in:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}>
			{#if v0}
				<div id={`e4-${k1}`} in:f1|global out:f0|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
			{/if}
		</div>
	{/each}
</output>
