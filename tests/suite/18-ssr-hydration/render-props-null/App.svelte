<script>
	let { name = 'fallback', ...rest } = $props();
</script>

<p>{name} [{Object.keys(rest).join()}]</p>
