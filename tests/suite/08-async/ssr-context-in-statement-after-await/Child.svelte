<script>
	import { getContext } from 'svelte';

	const setup = (id) => `${id} ${getContext('key')}`;
	const result = setup(await Promise.resolve(42));
</script>

<p>{result}</p>
