<script>
	let { n, s } = $props();
	$effect(() => {
		console.log('B ' + n);
		return () => console.log('B teardown ' + n + ' show=' + s.show + ' w=' + s.w);
	});
</script>

<span>{n}</span>
