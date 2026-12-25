<script>
	function counter() {}
	counter.n = 1;
</script>

<button on:click={() => (counter.n += 1)}>{counter.n}</button>
