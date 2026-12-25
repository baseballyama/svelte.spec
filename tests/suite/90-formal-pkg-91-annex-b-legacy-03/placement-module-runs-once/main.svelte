<script module>
	let x = 1;
	{
		$: console.log(x);
	}
	$: console.log(x + 10);
</script>

<button onclick={() => (x = 5)}>set</button>
