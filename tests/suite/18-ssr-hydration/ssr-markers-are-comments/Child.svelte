<script>
	let { n } = $props();
	const id = $props.id();
</script>

<li data-has-id={typeof id === 'string'}>{n}</li>
