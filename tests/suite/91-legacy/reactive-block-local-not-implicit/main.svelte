<script>
	let prop;
	function get_obj() {
		return { prop: 'p' };
	}
	$: {
		const obj = get_obj();
		prop = obj.prop;
	}
</script>

<p>{prop}</p>
