<script>
	let { onclick, label, ...rest } = $props();
	const f = globalThis.__f;
</script>

<span onclick={f.c} {...rest} data-target>{label}</span>
