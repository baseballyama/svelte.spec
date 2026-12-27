<script>
	const initial = (value) => value;
	let n = $state(initial(2));
	const log = (label, value) => {
		console.log(label);
		return value;
	};
</script>

<p>{a}|{b[1]}{b[2]}|{u}</p>{let a = $state(log('a', n)), b = $state.raw([a, 'b']), u = $state()}{const D = $derived(log('D', a * 2))}{#if a !== 3}<i>{b[0]}{D}</i>{:else}<b>{b[1]}{D}</b>{/if}<ul>{#each b as y}<li>{y}{a}</li>{/each}</ul><button onclick={() => { a = a + 1; }}>a</button><button onclick={() => { b = [a, n, D]; }}>b</button><button onclick={() => { u = 'u'; a = a; }}>u</button><button onclick={() => { n = 7; }}>n</button>
