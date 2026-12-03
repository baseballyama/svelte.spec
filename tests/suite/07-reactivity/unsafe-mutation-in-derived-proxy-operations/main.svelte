<script>
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});

	const obj = $state({ a: 1 });
	const arr = $state([1, 2, 3]);

	const writes = {
		'obj.a =': () => (obj.a = 2),
		'obj.a = same': () => (obj.a = 1),
		'obj.b =': () => (obj.b = 2),
		'delete obj.a': () => delete obj.a,
		'delete obj.missing': () => delete obj.missing,
		'defineProperty obj.c': () =>
			Object.defineProperty(obj, 'c', { value: 3, writable: true, enumerable: true, configurable: true }),
		'arr.length =': () => (arr.length = 0),
		'arr.push': () => arr.push(4),
		'arr[5] =': () => (arr[5] = 6)
	};

	function refused(write) {
		try {
			write();
			return false;
		} catch {
			return true;
		}
	}

	function take() {
		return JSON.stringify({ obj: $state.snapshot(obj), keys: Object.keys(obj), arr: $state.snapshot(arr), length: arr.length });
	}

	const initial = take();
	const allowed = $derived(Object.keys(writes).filter((name) => !refused(writes[name])));
	let snapshot = $state('');
</script>

<output>{allowed.join(', ')}</output>
<button onclick={() => (snapshot = take() === initial ? 'unchanged' : take())}>check</button>
<output>{snapshot}</output>
