<script>
	let x0 = $state(1);
	let x1 = $state(0);

	a: x1 = x0 + 1;
	console.log(x1);
</script>

<button onclick={() => (x0 = 5)}>set</button>
<button onclick={() => (x0 = 0)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
