<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	let o = $state(initial({ p: 'q' }));
	const steps = [
		() => { n = 2; },
		() => { o = null; },
		() => { n = 3; },
	];
	let step = 0;
</script>

<section><svelte:boundary>{let c = $state(n)}{const k = n * 10}{const d = $derived(c + n)}<p>{o.p}</p>{#snippet failed()}<b>{c}|{k}|{d}</b>{/snippet}</svelte:boundary></section>
<button onclick={() => steps[step++]()}>next</button>
