<script module>
	export function f($state) {
		return $state.raw(0);
	}
</script>

<script>
	let x = 0, y;
	$: y = x;
</script>

<p>text</p>
