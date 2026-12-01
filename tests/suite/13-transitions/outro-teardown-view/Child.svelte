<script>
	let { read } = $props();

	$effect(() => () => console.log('teardown', ...read()));
</script>

<span>child</span>
