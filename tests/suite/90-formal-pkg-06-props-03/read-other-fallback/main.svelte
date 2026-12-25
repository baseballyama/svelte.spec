<script>
	let { v } = $props();
	let { a = v } = {};
	export const f = () => a;
</script>
