<script>
	let paused = $state();
	let p2 = $state(true);
</script>

<audio bind:paused></audio>
<audio bind:paused={p2}></audio>
<button onclick={() => (p2 = false)}>play</button>
<button onclick={() => (p2 = true)}>pause</button>
<output>{paused} {p2}</output>
