<script>
	const { active } = $props();

	$effect.pre(() => {
		console.log('active changed', active);
	});
</script>

<p>{active ? 'active' : 'inactive'}</p>
