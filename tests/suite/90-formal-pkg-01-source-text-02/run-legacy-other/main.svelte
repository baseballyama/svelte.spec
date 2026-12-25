<script>
	let x0 = 1;

	outer: {
		console.log(x0);
		if (x0) {
			break outer;
		}
		console.log(7);
	}
</script>

<button onclick={() => (x0 = 5)}>set</button>
<button onclick={() => (x0 = 0)}>set</button>
<p>{x0}</p>
