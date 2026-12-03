<script>
	let { index, n } = $props();
	$effect.pre(() => console.log(`${index}: pre ${n}`));
	$effect(() => console.log(`${index}: effect ${n}`));
</script>

<li>{index}</li>
