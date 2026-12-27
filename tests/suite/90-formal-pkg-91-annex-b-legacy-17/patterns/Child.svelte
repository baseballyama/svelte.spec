<svelte:options runes={false} />

<script>
	let o = { a: 'a', b: 'b', d: { e: 'e', f: ['g', 'h'] }, x: 'x' };
	let l = ['i', { a: 'j' }];
	let s = 0;
</script>

<p><slot {o} {l} {s} /></p><button onclick={() => { o = { a: 1, b: 2, d: { e: 3, f: [4] }, none: 5 } }}>o</button><button onclick={() => { l = [7, { a: 8 }]; s = 0 }}>l</button>
