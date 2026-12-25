<script>
	let result = $state('?');

	$effect(() => {
		const target = new EventTarget();
		target.toJSON = () => ({ name: 'json' });
		const copy = $state.snapshot({ target });
		result = `${copy.target === target} ${copy.target.name}`;
	});
</script>

<p>{result}</p>
