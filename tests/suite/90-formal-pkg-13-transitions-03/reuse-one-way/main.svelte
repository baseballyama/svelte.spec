<script>
	import { event, f0, f1 } from './trace.js';

	let v0 = $state.raw(false);
	let v1 = $state.raw(f0);
	let v2 = $state.raw(0);


</script>

<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; v2 = 1; }}>set</button>
<button onclick={() => { v0 = true; v2 = 2; v1 = f1; }}>set</button>
<button onclick={() => { v1 = f0; }}>set</button>

<output>
	{#if v0}
		<div id="e1" in:v1={v2} out:v1={v2} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
</output>
