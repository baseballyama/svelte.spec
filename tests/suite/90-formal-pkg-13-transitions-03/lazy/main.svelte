<script>
	import { event, f0, f1, f2 } from './trace.js';
	import E5 from './E5.svelte';

	let v0 = $state.raw(true);
	let v1 = $state.raw(f0);
	let v2 = $state.raw(0);
	let v3 = $state.raw(false);

	const g = {
		get v0() {
			return v0;
		},
		get v1() {
			return v1;
		},
		get v2() {
			return v2;
		},
		get v3() {
			return v3;
		}
	};
</script>

<button onclick={() => { v1 = f1; }}>set</button>
<button onclick={() => { v2 = 1; }}>set</button>
<button onclick={() => { v0 = false; v2 = 2; v3 = true; }}>set</button>
<button onclick={() => { v1 = f2; v0 = true; }}>set</button>
<button onclick={() => { v1 = f0; v2 = 0; v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:v1={v2} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e2" out:v1={v2} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<div id="e3" in:v1={v2} out:v1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		<E5 id="e5" {g} />
	{/if}
	{#if v3}
		<div id="e4" in:v1={v2} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/if}
</output>
