<script>
	let v = $state('x');
</script>

<input bind:value={() => v + '!', (n) => (v = n)} />
<details bind:open={() => true, () => {}}></details>
