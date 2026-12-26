<script>
	let { xs } = $props();
</script>

{#each xs as x (x.id)}<li title={x.id}>{x.id}</li>{/each}
