<script>
	import Child from './Child.svelte';
</script>

<Child name="child 1" />
<svelte:window onping={() => console.log('window parent')} />
<svelte:document onping={() => console.log('document parent')} />
<svelte:body onping={() => console.log('body parent')} />
<div><Child name="child 2" /></div>
