<script>
	let paused = $state(true);
</script>

<audio bind:paused></audio>
<button onclick={() => (paused = false)}>play</button>
<output>{paused}</output>
