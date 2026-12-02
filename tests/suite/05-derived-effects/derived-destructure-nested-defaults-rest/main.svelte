<script>
	let source = $state({ foo: true, bar: [1, 2, { baz: 'baz' }] });
	let { foo, bar: [a, b = 'B', { baz }], ...rest } = $derived.by(() => {
		console.log('compute');
		return source;
	});
	let list = $state([1, 2, 3]);
	let [first, ...others] = $derived(list);
</script>

<button onclick={() => (source = { bar: [10, undefined, { baz: 'z' }], extra: 1 })}>change</button>
<button onclick={() => (list = [])}>empty</button>
<output>{foo} {a} {b} {baz} {JSON.stringify(rest)} {first} {JSON.stringify(others)}</output>
