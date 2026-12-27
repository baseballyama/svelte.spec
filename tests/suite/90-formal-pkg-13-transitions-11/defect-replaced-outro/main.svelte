<script>
	import { event_both, f0 } from './trace.js';

	let v0 = $state.raw(true);
	let v1 = $state.raw([1,2]);
</script>

<button onclick={() => { v1 = [2]; }}>set</button>
<button onclick={() => { v1 = [1,2]; }}>set</button>
<button onclick={() => { v1 = [2]; }}>set</button>
<button onclick={() => { v0 = false; }}>set</button>

<output>
	{#if v0}
		<div id="e1">
			{#each v1 as k2 (k2)}
				<div id={`e3-${k2}`} transition:f0 onintrostart={event_both} onintroend={event_both} onoutrostart={event_both} onoutroend={event_both}></div>
			{/each}
		</div>
	{/if}
</output>
