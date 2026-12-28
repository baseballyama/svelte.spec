<script>
	import Child from './Child.svelte';

	const o = { a: 1 };
	const p = $state(o);
	const list = $state([o]);
	const q = $state({ a: null });
	const plain = { a: 'x' };
	const other = { a: 'y' };
	let nothing;
	const throws = (f) => {
		try {
			f();
		} catch {
			return true;
		}
		return false;
	};

	export function all() {
		const results = [list.includes(o), list.includes(list[0]), throws(() => Array.prototype.includes.call(undefined, o))];
		const used = (q.a = {});
		q.a = {};
		const same = (q.a = q.a);
		results.push(throws(() => String((nothing.a = {}))));
		$state.snapshot(() => {});
		// svelte-ignore state_snapshot_uncloneable
		$state.snapshot(() => {});
		return [...results, typeof used, same === q.a];
	}
</script>

<input bind:value={plain.a} />
<!-- svelte-ignore binding_property_non_reactive -->
<input bind:value={other.a} />
<Child value={p} rested={p} missing={undefined} {throws} />
