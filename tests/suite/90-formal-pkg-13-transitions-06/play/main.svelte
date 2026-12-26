<script>
	import { f0, f1, f2 } from './trace.js';

	let v0 = $state.raw(true);
</script>

<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:f0></div>
		<div id="e2" in:f1 out:f2></div>
	{/if}
	<div id="e3" transition:f1></div>
</output>
