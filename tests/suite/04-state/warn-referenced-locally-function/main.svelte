<script>
	let a = $state(() => 1);
	let b = $state(function () {
		return 2;
	});
	console.log(a, b);
</script>

<p>{a()} {b()}</p>
