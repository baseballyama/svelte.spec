<script module>
	const O = { a: 1 };
	const A = [1, 2];
	const F = () => 1;
</script>

<script>
	const steps = [{ camelBar: false, foo: true, baz: A }, { camelBar: F, foo: F, baz: "x" }, { camelBar: A, foo: false, baz: true }, { camelBar: "y", foo: false, baz: false }];
	let i = $state(0);
	const v = $derived(steps[i]);
</script>

<button onclick={() => i++}>next</button>
<ffd-el-001 camelBar={v.camelBar} foo={v.foo} baz={v.baz}></ffd-el-001>
