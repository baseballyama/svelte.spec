<script>
	let { p } = $props();

	console.log('before');
	const v = await p;
	console.log('after', v);
</script>

<p>{v}</p>
