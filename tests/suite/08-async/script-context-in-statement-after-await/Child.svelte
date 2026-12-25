<script>
	import { getContext, onMount } from 'svelte';

	function setup(id) {
		onMount(() => console.log(`mounted ${id}`));
		return `${id} ${getContext('key')}`;
	}

	const result = setup(await Promise.resolve(42));
</script>

<p>{result}</p>
