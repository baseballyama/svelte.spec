<script>
	let { control } = $props();

	$effect.pre(() => {
		if (control.fail) throw new Error('oops');
	});
</script>
