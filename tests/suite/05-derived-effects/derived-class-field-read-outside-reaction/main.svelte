<script>
	class Item {
		constructor(n) {
			this.product = $derived(multiplier * n);
		}
	}

	let numbers = $state([1, 2, 3]);
	let multiplier = $state(1);

	let items = $derived(numbers.map((n) => new Item(n)));
	let products = $derived(items.map((item) => item.product));
</script>

<button onclick={() => (multiplier += 1)}>+1</button>
<button
	onclick={() => {
		numbers.push(numbers.length + 1);
		products;
	}}>add number</button
>

<p>{products.join(', ')}</p>
