<script>
	import { f0, f2, f3 } from './trace.js';

	let v0 = $state.raw(false);
	let v1 = $state.raw(true);
	let v2 = $state.raw([1,2]);
</script>

<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v2 = [1]; }}>set</button>
<button onclick={() => { v1 = false; }}>set</button>
<button onclick={() => { v1 = true; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v1 = false; }}>set</button>
<button onclick={() => { v0 = true; v1 = true; }}>set</button>

<output>
	{#if v0}
		<div id="e2" out:f2></div>
		<div id="e3" out:f0>
			{#if v1}
				<div id="e5" transition:f0></div>
				<div id="e6" out:f0|global></div>
			{/if}
		</div>
	{/if}
	{#each v2 as k7 (k7)}
		<div id={`e8-${k7}`} transition:f3|global></div>
	{/each}
</output>
