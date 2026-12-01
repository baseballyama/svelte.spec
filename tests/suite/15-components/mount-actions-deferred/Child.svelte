<script>
	function act() {
		console.log('action');
	}
	function att() {
		console.log('attach');
	}
	console.log('script');
</script>

<p use:act {@attach att}>child</p>
