<script>
	let result;
	try {
		result = $scopingMissingGlobalStore;
	} catch (e) {
		result = e.name;
	}
</script>

<p>{result}</p>
