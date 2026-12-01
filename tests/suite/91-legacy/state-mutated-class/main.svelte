<script>
	class Counter {}
	Counter.n = 1;
</script>

<button on:click={() => (Counter.n += 1)}>{Counter.n}</button>
