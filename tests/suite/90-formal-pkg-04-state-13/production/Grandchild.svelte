<script>
	let { v = $bindable() } = $props();
	export const refs = () => ({ v });
	export const ops = {};
</script>
