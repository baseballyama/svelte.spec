<script>
	import { f0, f1, f2, f3, f4 } from './trace.js';

	let v0 = $state.raw(true);
	let v1 = $state.raw(false);
</script>

<button onclick={() => { v1 = true; }}>set</button>
<button onclick={() => { v0 = false; v1 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:f0></div>
		<div id="e2" transition:f1></div>
		<div id="e3" transition:f2></div>
		<div id="e4" transition:f3></div>
		<div id="e5" transition:f4></div>
	{/if}
	{#if v1}
		<div id="e6" in:f1 out:f3></div>
		<div id="e7" in:f3></div>
		<div id="e8" out:f1></div>
	{/if}
</output>
