<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	let o = $state(initial({ p: { q: 0 } }));
	const steps = [
		() => { n = 2; },
		() => { n = 3; o = {}; },
		() => { n = 4; },
	];
	let step = 0;
</script>

<section><svelte:boundary>{@const { x, y = x + 1 } = { x: n * 10 }}{@const z = y + x}<p>{o.p.q}{x}</p>{#snippet failed()}<b>{x}|{y}|{z}|{w}</b>{@const w = 'w' + z}{/snippet}</svelte:boundary></section>
<button onclick={() => steps[step++]()}>next</button>
