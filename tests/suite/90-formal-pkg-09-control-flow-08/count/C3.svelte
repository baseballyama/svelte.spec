<script>
	let { xs } = $props();
</script>

{#each xs as x (x)}{#await x then v}<b>{v}</b>{/await}{/each}
