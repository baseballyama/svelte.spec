<script>
	let { v } = $props();
	const d = $derived.by(v);
	$effect(v);
	export const f = () => d;
</script>
