<script>
	let kind = $state('array');
	let n = $state(2);
	function* gen(count) {
		for (let i = 0; i < count; i++) yield 'g' + i;
	}
	const collection = $derived(
		kind === 'array' ? Array.from({ length: n }, (_, i) => 'a' + i)
		: kind === 'set' ? new Set(Array.from({ length: n }, (_, i) => 's' + i))
		: kind === 'generator' ? gen(n)
		: kind === 'string' ? 'xyz'.slice(0, n)
		: { length: n, 0: 'l0', 1: 'l1', 2: 'l2' }
	);
</script>

<button onclick={() => n++}>more</button>
<button onclick={() => (kind = 'set')}>set</button>
<button onclick={() => (kind = 'generator')}>generator</button>
<button onclick={() => (kind = 'string')}>string</button>
<button onclick={() => (kind = 'array-like')}>array-like</button>
<p>{#each collection as v, i}<span>{i}{v}</span>{/each}</p>
