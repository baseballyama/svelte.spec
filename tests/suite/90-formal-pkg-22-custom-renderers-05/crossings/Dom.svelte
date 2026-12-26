<script>
	import Back from './Back.svelte';
	let { p, q, children } = $props();
</script>
<p onclick={p}>{@render children?.()}</p><Back {p} />
