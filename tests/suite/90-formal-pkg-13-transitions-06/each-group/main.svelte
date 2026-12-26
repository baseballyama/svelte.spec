<script>
	import { f0 } from './trace.js';

	let v0 = $state.raw([1,2,3]);
</script>

<button onclick={() => { v0 = [2,3]; }}>set</button>
<button onclick={() => { v0 = []; }}>set</button>
<button onclick={() => { v0 = [3,1,4]; }}>set</button>

<output>
	{#each v0 as k1 (k1)}
		<div id={`e1-${k1}`} transition:f0></div>
	{/each}
</output>
