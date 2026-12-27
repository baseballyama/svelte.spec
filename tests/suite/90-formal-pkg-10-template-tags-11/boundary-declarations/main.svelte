<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	let o = $state(initial({ p: 'q' }));
	const steps = [
		() => { n = 2; },
		() => { o = null; },
	];
	let step = 0;
</script>

<section><svelte:boundary>{let c = $state(n)}{const k = n * 10}{@const t = c + k + n}{const d = $derived(t + n)}{const y = 42}<p>{c}|{k}|{t}|{d}|{o.p}</p>{#snippet failed()}<b>{y}</b>{/snippet}</svelte:boundary></section>
<button onclick={() => steps[step++]()}>next</button>
