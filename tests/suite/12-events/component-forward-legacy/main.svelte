<script>
	import Child from './Child.svelte';
</script>

<Child label="x" onclick={() => console.log('click')} onping={() => console.log('ping')} onlabel="text" />
