<script>
	let { a, ...rest } = $props();
	export const f = () => rest.$$slots;
</script>
