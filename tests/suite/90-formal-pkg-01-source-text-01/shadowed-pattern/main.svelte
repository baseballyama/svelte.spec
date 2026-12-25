<script>
	let x = 0, y;
	const f = ({ $state, a: [$derived], ...$props }) => $state + $derived + $props;
	$: y = x;
</script>

<p>text</p>
