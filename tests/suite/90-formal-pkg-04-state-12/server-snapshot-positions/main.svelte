<script>
	let data = $state({ n: 1, in: { m: 2 }, list: [1, { k: 'k' }], f: (_) => {
		return undefined;
	} });
	data.self = data;
	let take = (x) => {
		return $state.snapshot(x);
	};
	let box = { copy: /* svelte-ignore state_snapshot_uncloneable */ $state.snapshot(data) };
	let returned = take(data.in);
	let later = undefined;
	later = $state.snapshot(data);
	data.n = 10;
	data.in.m = 20;
	data.list.push(3);
	data.list[1].k = 'changed';
</script>

<p>{box.copy.n} {box.copy.in.m} {box.copy.list.length} {box.copy.list[1].k}</p>
<p>{later.self.self.n} {(later.self === later)} {(later.f === data.f)}</p>
<p>{returned.m} {data.n} {data.in.m}</p>
