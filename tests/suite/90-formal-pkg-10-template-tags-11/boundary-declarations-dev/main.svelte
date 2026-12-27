<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	const steps = [
		() => { n = 2; },
	];
	let step = 0;
</script>

<section><svelte:boundary>{const k = n * 10}{@const t = k + n}<p>{t}</p></svelte:boundary></section>
<button onclick={() => steps[step++]()}>next</button>
