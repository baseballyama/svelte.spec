<script>
	let { read } = $props();

	$effect(() => () => console.log(...read()));
</script>

child
