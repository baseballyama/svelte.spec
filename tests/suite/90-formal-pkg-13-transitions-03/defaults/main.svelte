<script>
	import { event, f0, f1 } from './trace.js';

	let v0 = $state.raw(false);
	let v1 = $state.raw(f0);


</script>

<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v1 = f1; v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:v1={0} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
	{#if v0}
		<div id="e2" transition:v1={1} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
	{#if v0}
		<div id="e3" transition:v1={2} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
	{#if v0}
		<div id="e4" transition:v1={3} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
	{#if v0}
		<div id="e5" transition:v1={4} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
	{#if v0}
		<div id="e6" transition:v1={5} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
	{#if v0}
		<div id="e7" transition:v1={6} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
	{#if v0}
		<div id="e8" transition:v1={7} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
</output>
