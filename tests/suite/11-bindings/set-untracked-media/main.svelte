<script>
	let el;
	let count = $state(0);

	$effect(() => {
		console.log('effect');
		el.dispatchEvent(new window.Event('volumechange'));
	});

	const set = () => console.log($effect.tracking(), count);
</script>

<audio bind:this={el} bind:volume={() => 0.5, set}></audio>
<button onclick={() => count++}>count</button>
