<script>
	let a = 1;
	function f() {
		$: a = 2;
	}
</script>

<p>{a}{typeof f}</p>
