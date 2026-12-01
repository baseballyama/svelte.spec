<script>
	function f($x, ...$rest) {
		return [$x, $rest];
	}
	const g = ({ $a }, [$b]) => [$a, $b];
</script>

<button onclick={($event) => console.log($event, f, g)}>x</button>
