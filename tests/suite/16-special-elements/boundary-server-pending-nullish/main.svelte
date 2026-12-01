<script>
	let { p } = $props();
	let q = null;
</script>

<svelte:boundary pending={p}><p>content p</p></svelte:boundary>
<svelte:boundary pending={q}><p>content q</p></svelte:boundary>
<svelte:boundary pending={null}><p>content null</p></svelte:boundary>
