<script>
	let x0 = $state(1);

	outer: {
		console.log(x0);
		if (x0) {
			break outer;
		}
		console.log(7);
	}
	console.log(x0 + 100);
</script>

<button onclick={() => (x0 = 5)}>set</button>
<button onclick={() => (x0 = 0)}>set</button>
<p>{x0}</p>
