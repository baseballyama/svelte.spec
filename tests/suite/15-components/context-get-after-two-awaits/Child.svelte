<script>
	import { getContext } from 'svelte';
	const first = await Promise.resolve('one');
	const second = await Promise.resolve('two');
	const value = getContext('key');
</script>

<p>{first} {second} {value}</p>
