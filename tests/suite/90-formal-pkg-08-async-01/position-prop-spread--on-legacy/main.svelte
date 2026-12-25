<script>
	import Child from './Child.svelte';
	const get = (value) => Promise.resolve(value);
	const f = () => {};
</script>

<Child {...await get({})} />
