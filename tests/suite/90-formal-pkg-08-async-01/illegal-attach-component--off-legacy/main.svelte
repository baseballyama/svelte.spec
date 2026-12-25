<script>
	import Child from './Child.svelte';
	const get = (value) => Promise.resolve(value);
	const f = () => {};
	let value = '';
	let o = {};
</script>

<Child {@attach await get(f)} />
