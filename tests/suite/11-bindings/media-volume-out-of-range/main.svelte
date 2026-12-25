<script>
	let volume = $state(0.5);
</script>

<audio bind:volume></audio>
<button onclick={() => (volume = 2)}>loud</button>
<output>{volume}</output>
