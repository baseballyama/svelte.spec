<script>
	import { f0, f1 } from './trace.js';

	let v0 = $state.raw(false);
</script>

<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:f0></div>
		<div id="e2" transition:f1></div>
	{/if}
</output>
