<script>
	let x = $state(1);
	{
		$: console.log(x);
	}
	a: $: console.log(x + 10);
</script>

<button onclick={() => (x = 5)}>set</button>
<p>{x}</p>
