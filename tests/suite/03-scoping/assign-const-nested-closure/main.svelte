<script>
	const foo = 'hello';
	function outer() {
		function inner() {
			foo = 1;
		}
		return inner;
	}
</script>

<p>{typeof outer}</p>
