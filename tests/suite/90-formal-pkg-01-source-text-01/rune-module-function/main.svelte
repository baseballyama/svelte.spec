<script module>
	export function f() {
		$effect(() => {});
	}
</script>

<script>
	let x = 0, y;
	$: y = x;
</script>

<p>text</p>
