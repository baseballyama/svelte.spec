<script module>
	await 1;
</script>

<script>
	let x = 0, y;
	$: y = x;
</script>

{await x}
