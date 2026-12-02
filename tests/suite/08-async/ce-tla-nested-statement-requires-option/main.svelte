<script>
	let value = $state(0);
	if (true) {
		{
			value = await Promise.resolve(1);
		}
	}
</script>

<p>{value}</p>
