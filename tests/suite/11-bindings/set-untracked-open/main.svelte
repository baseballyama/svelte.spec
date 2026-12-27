<script>
	let el;
	let count = $state(0);

	$effect(() => {
		console.log('effect');
		el.dispatchEvent(new window.Event('toggle'));
	});

	const set = () => console.log($effect.tracking(), count);
</script>

<details bind:this={el} bind:open={() => true, set}></details>
<button onclick={() => count++}>count</button>
