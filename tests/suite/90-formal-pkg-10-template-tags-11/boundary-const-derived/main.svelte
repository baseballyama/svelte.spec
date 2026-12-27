<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	const steps = [
		() => { n = 2; },
	];
	let step = 0;
</script>

<section><svelte:boundary>{const d = $derived(n * 2)}{@const e = d + 1}<p>{e}</p></svelte:boundary></section>
<button onclick={() => steps[step++]()}>next</button>
