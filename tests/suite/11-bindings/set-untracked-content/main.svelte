<script>
	let el;
	let count = $state(0);

	$effect(() => {
		console.log('effect');
		el.dispatchEvent(new window.Event('input'));
	});

	const set = () => console.log($effect.tracking(), count);
</script>

<div contenteditable="true" bind:this={el} bind:textContent={() => 'a', set}></div>
<button onclick={() => count++}>count</button>
