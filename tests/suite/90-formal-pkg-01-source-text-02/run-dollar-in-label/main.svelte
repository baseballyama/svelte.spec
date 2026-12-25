<script>
	let x0 = $state(2);

	a: $: console.log(x0);
</script>

<button onclick={() => (x0 = 5)}>set</button>
<button onclick={() => (x0 = 0)}>set</button>
<p>{x0}</p>
