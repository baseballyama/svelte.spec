<script>
	const props = $props();
	const id = $props.id();
	const t = $effect.tracking();
</script>

<p id={id}>{t} {Object.keys(props).length}</p>
