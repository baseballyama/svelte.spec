<script>
	import { untrack } from 'svelte';
	import { event, f0 } from './trace.js';

	let v0 = $state.raw(1);
	let v1 = $state.raw([1,2]);
	let v2 = $state.raw(f0);
	let v3 = $state.raw(0);


</script>

<button onclick={() => { v1 = [2,3]; }}>set</button>
<button onclick={() => { v3 = 1; v0 = 2; v1 = [1,2,3]; }}>set</button>
<button onclick={() => { v0 = 1; v1 = []; }}>set</button>
<button onclick={() => { v0 = 3; }}>set</button>

<output>
	{#key v0}
		<div id={`e1-${untrack(() => v0 + 1)}`} transition:v2={v3} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/key}
	{#each v1 as k2 (k2)}
		<div id={`e2-${k2}`} transition:v2={v3} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
	{/each}
</output>
