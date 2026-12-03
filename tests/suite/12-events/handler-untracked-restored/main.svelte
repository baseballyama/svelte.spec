<script>
	let count = $state(0);
	let other = $state(0);
	let button;
	let p;

	$effect(() => {
		button.click();
		p.dispatchEvent(new CustomEvent('ping'));
		console.log('effect', other);
	});

	const d = $derived.by(() => {
		p?.dispatchEvent(new CustomEvent('ping'));
		return other * 10;
	});
</script>

<button bind:this={button} onclick={() => console.log('click', count)}>x</button>
<p bind:this={p} onping={() => console.log('ping', count)}></p>
<button onclick={() => other++}>other</button>
<button onclick={() => count++}>count</button>
<output>{d}</output>
