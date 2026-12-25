<script>
	const C = 'outer';

	function create() {
		try {
			return typeof class C extends (typeof C, Object) {};
		} catch (error) {
			return error.name;
		}
	}
</script>

<p>{C} {create()}</p>
