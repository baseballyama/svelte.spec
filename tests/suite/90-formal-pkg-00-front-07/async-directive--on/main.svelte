<script>
	const p = Promise.resolve(1);
	const act = () => {};
</script>

<p use:act={await p}>x</p>
