<script>
	let { label, ...rest } = $props();
	const f = globalThis.__f;
</script>

<span {...rest} onclick={f.b} data-target>{label}</span>
