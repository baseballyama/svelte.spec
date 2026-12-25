<script>
	import { event, f0 } from './trace.js';

	let v0 = $state.raw(false);
	let v1 = $state.raw(f0);
	let v2 = $state.raw(undefined);
	let v3 = $state.raw(null);
	let v4 = $state.raw(2);
	let v5 = $state.raw([4,5]);


</script>

<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:v1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e2" transition:v1={v2} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e3" transition:v1={v3} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e4" transition:v1={v4} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e5" transition:v1={v5} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e6" transition:v1={undefined} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e7" transition:v1={null} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e8" transition:v1={0} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e11" in:v1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e12" in:v1={v2} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e13" in:v1={v3} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e14" in:v1={v4} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e15" in:v1={v5} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e16" in:v1={undefined} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e17" in:v1={null} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e18" in:v1={0} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e21" out:v1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e22" out:v1={v2} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e23" out:v1={v3} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e24" out:v1={v4} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e25" out:v1={v5} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e26" out:v1={undefined} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e27" out:v1={null} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e28" out:v1={0} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
</output>
