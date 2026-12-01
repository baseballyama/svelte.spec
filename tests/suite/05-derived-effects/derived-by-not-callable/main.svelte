<script>
	let d = $derived.by(5);
	console.log('declared');
	function read() {
		try {
			console.log(d);
		} catch (e) {
			console.log(e instanceof TypeError);
		}
	}
	read();
	read();
</script>
