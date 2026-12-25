<script>
	let { v, a = v, b = [v, { v }], c = $bindable(v) } = $props();
	export const f = () => [a, b, c];
</script>
