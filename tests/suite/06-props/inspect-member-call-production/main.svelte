<script>
	let count = $state(0);

	try {
		$inspect(count).foo();
		console.log('no error');
	} catch (e) {
		console.log(e instanceof TypeError);
	}
</script>
