<script>
	import Child from './Child.svelte';

	const object = $state({ count: 0, items: null });
	const plain = { count: 0 };
	const proxy = $state(plain);
	let result = $state('');

	function run() {
		console.log(object);
		const pushed = (object.items ??= []);
		const snapshot = $state.snapshot({ f() {} });
		result = [proxy === plain, [proxy].includes(plain), Array.isArray(pushed), typeof snapshot.f].join(' ');
	}
</script>

<button onclick={run}>run</button>
<Child {object} />
<p>{result}</p>
