<script>
	let { name } = $props();
</script>

<svelte:window onping={() => console.log('window ' + name)} />
<svelte:document onping={() => console.log('document ' + name)} />
<svelte:body onping={() => console.log('body ' + name)} />
