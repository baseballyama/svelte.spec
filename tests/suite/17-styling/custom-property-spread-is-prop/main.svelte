<script>
	import Child from './Child.svelte';
	const obj = { '--x': 'red' };
</script>

<Child {...obj} />
<Child {...{ '--x': 'red' }} />
