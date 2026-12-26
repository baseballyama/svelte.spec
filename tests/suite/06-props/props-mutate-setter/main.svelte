<script>
	import Child from './Child.svelte';

	class Counter {
		n = $state(0);
	}
	const counter = new Counter();
</script>

<Child value={counter} />
<p>{counter.n}</p>
