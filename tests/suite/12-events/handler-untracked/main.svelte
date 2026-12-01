<script>
	let count = $state(0);
	let button;
	let p;

	$effect(() => {
		console.log('effect');
		button.click();
		p.dispatchEvent(new CustomEvent('ping'));
	});
</script>

<button bind:this={button} onclick={() => console.log('click', count)}>x</button>
<p bind:this={p} onping={() => console.log('ping', count)}></p>
<button onclick={() => count++}>add</button>
