<script>
	import Child from './Child.svelte';

	const obj = $state({ x: 'p' });
</script>

<Child {...obj} />
<p>{obj.x}</p>
