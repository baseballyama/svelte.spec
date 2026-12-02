<script>
	let count = $state(1);

	let { squared, cubed } = $derived(await { squared: count ** 2, cubed: count ** 3 });
	let [first, second] = $derived(await Promise.resolve([count, count + 1]));
</script>

<button onclick={() => count++}>increment</button>

<output>{count} {squared} {cubed} {first} {second}</output>
