<script>
	import Child from './Child.svelte';
</script>

<Child {...{ '': 'e', empty: 'wrong' }} />
