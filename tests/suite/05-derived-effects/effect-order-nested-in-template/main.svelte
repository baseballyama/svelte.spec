<script>
	$effect(() => {
		console.log('top-level effect');
	});

	function template() {
		$effect(() => {
			console.log('template effect');
		});
		return 'x';
	}
</script>

<p>{template()}</p>
