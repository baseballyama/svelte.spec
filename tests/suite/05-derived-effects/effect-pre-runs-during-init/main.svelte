<script>
	let n = $state(0);
	console.log('before');
	$effect.pre(() => {
		console.log('pre', n);
	});
	console.log('after');
</script>

<p>{n}</p>
