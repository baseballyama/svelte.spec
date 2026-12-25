<script>
	import Child from './Child.svelte';
</script>

<Child title={typeof b}>
	{@const b = 'inner'}
	<i>{typeof b}</i>
</Child>
<i>{typeof b}</i>
