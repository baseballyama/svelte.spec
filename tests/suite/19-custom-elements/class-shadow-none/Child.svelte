<svelte:options customElement={{ tag: 'ce-t-shadow-none', shadow: 'none' }} />

<script>
	let { name = 'world' } = $props();
</script>

<p class="red">hello {name}</p>

<style>
	.red {
		color: red;
	}
</style>
