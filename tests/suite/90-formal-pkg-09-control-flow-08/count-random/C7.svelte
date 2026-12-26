<script>
	let { xs } = $props();
</script>

{#each xs as x}<i class={x.t}><svelte:boundary>{x.t} </svelte:boundary></i>{/each}<p>end</p>
