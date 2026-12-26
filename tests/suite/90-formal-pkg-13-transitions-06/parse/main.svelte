<script>
	import { f0, f1, f2, f3, f4, f5, f6, f7 } from './trace.js';

	let v0 = $state.raw(false);
</script>

<button onclick={() => { v0 = true; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1" transition:f0></div>
		<div id="e2" transition:f1></div>
		<div id="e3" transition:f2></div>
		<div id="e4" transition:f3></div>
		<div id="e5" transition:f4></div>
		<div id="e6" transition:f5></div>
		<div id="e7" transition:f6></div>
		<div id="e8" transition:f7></div>
	{/if}
</output>
