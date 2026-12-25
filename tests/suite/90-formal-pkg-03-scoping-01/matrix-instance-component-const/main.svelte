<script>
	import Child from './Child.svelte';
	const b = 'instance';
</script>

<Child title={b}>
	{@const b = 'inner'}
	<i>{b}</i>
</Child>
<i>{b}</i>
