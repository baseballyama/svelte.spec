<script>
	let count = $state(0);
</script>

<button onclick={() => count++}>a</button>
<button on:click={() => count++}>b</button>
