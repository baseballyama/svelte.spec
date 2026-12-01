<script>
	const arrayLike = { length: 3, 0: 'a', 2: 'c' };
	const set = new Set(['x', 'y']);
	const map = new Map([['k1', 1], ['k2', 2]]);
	function* generate() {
		yield 'g1';
		yield 'g2';
	}
	const iterable = { *[Symbol.iterator]() { yield 'i1'; yield 'i2'; } };
</script>

<p>{#each ['a', 'b'] as v, i}[{i}:{v}]{/each}</p>
<p>{#each arrayLike as v, i}[{i}:{String(v)}]{/each}</p>
<p>{#each set as v, i}[{i}:{v}]{/each}</p>
<p>{#each map as [k, v], i}[{i}:{k}={v}]{/each}</p>
<p>{#each generate() as v, i}[{i}:{v}]{/each}</p>
<p>{#each iterable as v, i}[{i}:{v}]{/each}</p>
<p>{#each 'ab' as v, i}[{i}:{v}]{/each}</p>
