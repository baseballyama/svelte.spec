<script>
	let u = $state(1);
	let a = $state([[], [], []]);
</script>

<input type="checkbox" bind:group={a[u + 1]} value="a" />
<input type="checkbox" bind:group={a[u - 1]} value="b" />
<p>{JSON.stringify(a)}</p>
