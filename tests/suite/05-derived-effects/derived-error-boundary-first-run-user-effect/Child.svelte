<script>
	$effect(() => {
		const d = $derived.by(() => {
			throw 'boom';
		});
		let value = 'not read';
		try {
			value = d;
		} catch {
			value = 'thrown';
		}
		console.log(value);
	});
</script>

<p>child</p>
