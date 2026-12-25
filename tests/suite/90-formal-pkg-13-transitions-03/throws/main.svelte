<script>
	import { event, f0 } from './trace.js';

	let v0 = $state.raw(false);
	let v1 = $state.raw(f0);
	let v2 = $state.raw(0);


</script>

<button onclick={() => { v0 = true; }}>set</button>

<output>
	<svelte:boundary>
		{#if v0}
			<div id="e1" transition:v1={0} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
			<div id="e2" transition:v1={1} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
			<div id="e3" transition:v1={0} onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event}></div>
		{/if}
		{#snippet failed()}failed{/snippet}
	</svelte:boundary>
</output>
