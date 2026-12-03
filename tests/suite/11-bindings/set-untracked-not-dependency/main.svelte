<script>
	let text = $state('');
	let other = $state(0);
	const target = {
		get text() {
			return text;
		},
		set text(v) {
			console.log(`set ${v} ${other}`);
			text = v;
		}
	};
	let input;
	$effect(() => {
		console.log('effect');
		input.value = 'typed';
		input.dispatchEvent(new window.Event('input'));
	});
</script>

<input bind:value={target.text} bind:this={input} />
<button onclick={() => other++}>other</button>
<output>{text} {other}</output>
