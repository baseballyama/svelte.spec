<script>
	let { ...rest } = $props();

	try {
		rest.b = 1;
		console.log('no error');
	} catch (e) {
		console.log(e instanceof TypeError);
	}
</script>

<p>{rest.b}</p>
