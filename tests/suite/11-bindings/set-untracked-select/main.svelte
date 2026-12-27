<script>
	let el;
	let count = $state(0);

	$effect(() => {
		console.log('effect');
		el.dispatchEvent(new window.Event('change'));
	});

	const set = () => console.log($effect.tracking(), count);
</script>

<select bind:this={el} bind:value={() => 'a', set}><option>a</option></select>
<button onclick={() => count++}>count</button>
