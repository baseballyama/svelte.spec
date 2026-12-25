<script>
	import Child from './Child.svelte';
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = $state('');
	let o = $state({});
</script>

<Child {@attach await get(f)} />
