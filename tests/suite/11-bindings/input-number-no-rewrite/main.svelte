<script>
	let n = $state(0);
</script>

<input type="number" bind:value={n} />
<button onclick={() => (n = 0)}>zero</button>
<button onclick={() => (n = 2)}>two</button>
