<script>
	let x = 0, y;
	const o = { $state: 1, $derived() {} };
	$: y = x;
</script>

{o.$state}
