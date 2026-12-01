<script>
	let { value } = $props();
	const initial = value;
	$effect(() => {
		console.log('mount ' + initial);
		return () => console.log('destroy ' + initial);
	});
</script>

<span>{initial}:{value}</span>
