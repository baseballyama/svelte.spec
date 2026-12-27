<svelte:options runes={false} />

<script>
	let o = { a: 'a', b: 'b', d: { e: 'e', f: ['g', 'h'] }, x: 'x', y: 'y' };
	let l = ['i', { a: 'j' }];
</script>

<p><slot {o} {l} /></p><button onclick={() => { o = { a: 1, b: 2, d: { e: 3, f: [4] }, none: 5, y: 6 } }}>o</button><button onclick={() => { l = [7, { a: 8 }, 9, 10] }}>l</button>
