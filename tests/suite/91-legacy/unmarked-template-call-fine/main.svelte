<script>
	let count = 0;
	function double() {
		return count * 2;
	}
</script>

<button on:click={() => (count += 1)}>{count}</button>
<p>{double()}</p>
