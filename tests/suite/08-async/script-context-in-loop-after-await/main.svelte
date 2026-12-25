<script>
	import { getContext, setContext } from 'svelte';

	setContext('offset', 1);

	let total = 0;
	for (const value of [1, 2]) {
		total += value + getContext('offset');
		await 0;
	}
</script>

<p>{total}</p>
