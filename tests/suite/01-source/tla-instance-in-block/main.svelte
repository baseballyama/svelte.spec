<script>
	let v = $state(0);
	if (true) {
		v = await Promise.resolve(1);
	}
</script>

<p>{v}</p>
