<script>
	let { a } = $props();
	let n = $state(0);
</script>

<button onclick={() => n++}>{a} {n}</button>

<style>
	button {
		color: red;
	}
</style>
