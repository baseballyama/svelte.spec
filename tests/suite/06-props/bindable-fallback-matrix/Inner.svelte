<script>
	let { readonly, readonlyWithDefault = 1, binding = $bindable() } = $props();
</script>

<p>{readonly} {readonlyWithDefault} {binding}</p>
<button onclick={() => (binding = 5)}>5</button>
<button onclick={() => (binding = undefined)}>undefined</button>
