<script>
	let count = 0;
</script>

<button on:click={() => count++}>inc</button>
<slot {count} double={count * 2} />
