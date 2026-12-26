<script>
	import Child from './Child.svelte';

	const o = { a: 1 };
	const plain = { a: 'x' };
	const p = $state(o);
	const q = $state({ a: null });
	const list = $state([o]);

	export function all() {
		console.log(p);
		const same = [p === o, p !== o, p == o, p != o, p === p];
		const found = list.includes(o);
		const copy = $state.snapshot(() => {});
		const value = (q.a = {});
		return [...same, found, typeof copy, typeof value];
	}
</script>

<input bind:value={plain.a} />
<Child value={p} />
