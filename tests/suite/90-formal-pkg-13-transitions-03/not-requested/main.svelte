<script>
	import { event, f0 } from './trace.js';

	let v0 = $state.raw(true);
	let v1 = $state.raw(true);
	let v2 = $state.raw(f0);


</script>

<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v1 = false; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" in:v2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		{#if v1}
			<div id="e2" transition:v2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
			<div id="e3" in:v2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
			<div id="e4" out:v2|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		{/if}
	{/if}
</output>
