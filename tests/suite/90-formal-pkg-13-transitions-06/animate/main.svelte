<script>
	import { a0, f1 } from './trace.js';

	let v0 = $state.raw([1,2,3]);
</script>

<button onclick={() => { v0 = [2,1,3]; }}>set</button>
<button onclick={() => { v0 = [1,2]; }}>set</button>

<output>
	{#each v0 as k1 (k1)}
		<div id={`e1-${k1}`} transition:f1 animate:a0></div>
	{/each}
</output>
