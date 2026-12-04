<script>
	let { onclick, label, ...rest } = $props();
	const f = globalThis.__f;
</script>

<span {...rest} data-target>{label}</span>
