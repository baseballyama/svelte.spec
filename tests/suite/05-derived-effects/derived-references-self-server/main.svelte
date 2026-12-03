<script>
	let n = $state(0);
	let d = $derived.by(() => n + d);
	let result;
	try {
		result = 'value ' + d;
	} catch {
		result = 'threw';
	}
</script>

<p>{result}</p>
