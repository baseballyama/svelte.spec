<script>
	let { xs, o } = $props();
</script>

{#each xs as x}<i>{x}</i>{:else}<p>{o.p.q}</p>{/each}
