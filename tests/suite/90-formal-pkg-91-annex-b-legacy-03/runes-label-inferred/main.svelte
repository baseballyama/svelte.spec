<script module>
	let y;
	$: y = 1;
</script>

<script>
	let x = $state(0);
	{
		$: x = 2;
	}
</script>

{x}
