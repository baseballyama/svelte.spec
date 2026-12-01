<script>
	class Box {
		value = $state(1);
		computed = $derived.by(() => {
			console.log('compute');
			return this.value + 1;
		});
	}
	const box = new Box();
	console.log('constructed');
</script>

<button onclick={() => console.log(box.computed)}>read</button>
