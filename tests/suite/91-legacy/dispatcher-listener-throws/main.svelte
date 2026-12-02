<script>
	import Child from './Child.svelte';
</script>

<Child on:e={() => { throw new Error('boom'); }} on:e={() => console.log('second')} />
