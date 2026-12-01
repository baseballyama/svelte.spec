<script>
	import Child from './Child.svelte';
</script>

<Child on:ping|once={() => console.log('ping')} />
