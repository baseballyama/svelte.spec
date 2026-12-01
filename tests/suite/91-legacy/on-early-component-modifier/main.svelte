<script>
	import Child from './Child.svelte';
</script>

<Child on:ping|preventDefault={() => {}} />
