<script>
	const p = Promise.resolve(1);
	
</script>

<p>{(async () => await p)() && 1}</p>
