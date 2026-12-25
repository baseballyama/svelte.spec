<script>
	let x0 = $state(1);

	console.log(1);
	a: console.log(2);
	console.log(3);
	b: {
		x0 = 9;
		console.log(x0);
	}
	console.log(x0);
</script>

<button onclick={() => (x0 = 5)}>set</button>
<button onclick={() => (x0 = 0)}>set</button>
<p>{x0}</p>
