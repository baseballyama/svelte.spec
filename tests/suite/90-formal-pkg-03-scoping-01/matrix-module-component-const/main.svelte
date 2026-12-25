<script module>
	const b = 'module';
</script>

<script>
	import Child from './Child.svelte';
</script>

<Child title={b}>
	{@const b = 'inner'}
	<i>{b}</i>
</Child>
<i>{b}</i>
