<script>
	import { writable } from 'svelte/store';
	let foo = writable(0);
	const before = $foo;
	foo = writable(42);
	const after = $foo;

	function observable(store) {
		return { subscribe: (cb) => ({ unsubscribe: store.subscribe(cb) }) };
	}
	let obs = observable(writable(1));
	obs = observable(writable(2));

	const context = { store1: writable(31), store2: writable(32) };
	let store1;
	let store2;
	({ store1, store2 } = context);
</script>

<p>{before} {after} {$foo} {$obs} {$store1} {$store2}</p>
