<script>
	import { f0, f1, f2, f3 } from './trace.js';

	let v0 = $state.raw(true);
</script>

<button onclick={() => { v0 = false; }}>set</button>
<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:f0></div>
		<div id="e2" transition:f1></div>
		<div id="e3" transition:f2></div>
		<div id="e4" transition:f3></div>
		<div id="e5" in:f1 out:f0></div>
		<div id="e6" out:f2></div>
	{/if}
</output>
