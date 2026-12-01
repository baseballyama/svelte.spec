<script>
	import Counter from './Counter.svelte';

	class Box {
		count = $state(0);
	}

	let object = $state({ count: 0 });
	const box = new Box();
</script>

<Counter bind:object {box} />
