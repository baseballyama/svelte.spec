<script>
	console.log('script');
	function log(value) {
		console.log('template');
		return value;
	}
	console.log('script end');
</script>

<p>{log('a')}</p>
