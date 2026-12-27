<script>
	let { x = $bindable(), child } = $props();
	child.get = () => x;
	child.set = (v) => (x = v);
</script>
