<script>
	import Child from './Child.svelte';

	const calls = (globalThis.__calls = []);
	const f = () => calls.push('f');
</script>

<Child onclick="text" label="go" />
