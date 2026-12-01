<script>
	let a = 1;
	let other = 0;
	$: b = (other = a * 3, a + 1);
</script>

<p>{b} {other}</p>
