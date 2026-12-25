<script>
	let { x = $bindable() } = $props();
	export const unused = 0;
</script>

<button onclick={() => { x = {}; }}>x</button>
