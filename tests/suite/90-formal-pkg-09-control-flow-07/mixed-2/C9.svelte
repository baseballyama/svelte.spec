<script>
	let { value, a, b } = $props();
	const initial = value;
	console.log('init C9 ' + initial);
</script>

<em>{(b || a)}</em>
