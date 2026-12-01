<script>
	let { label = 'x' } = $props();
</script>

<p>{label}</p>
<slot />
<slot name="named">fallback</slot>
