<script>
	import Inner from './Inner.svelte';
</script>

<svelte:window onping={() => console.log('window')} />
<svelte:document onping={() => console.log('document')} />
<svelte:body onping={() => console.log('body')} />

<Inner />
