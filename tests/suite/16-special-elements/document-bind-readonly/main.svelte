<script>
	let state = $state();
</script>

<svelte:document bind:visibilityState={state} />
<button onclick={() => (state = 'hidden-by-user')}>set</button>
<output>{state}</output>
