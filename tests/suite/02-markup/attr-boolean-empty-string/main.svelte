<script>
	let { empty = '' } = $props();
</script>

<input required={empty} /><input required={''} /><input required="" />
