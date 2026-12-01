<script>
	let width = $state(0);
	let online = $state();
</script>

<svelte:window bind:innerWidth={width} bind:online />
<button onclick={() => { width = 5; online = 'maybe'; }}>set</button>
<output>{width} {online}</output>
