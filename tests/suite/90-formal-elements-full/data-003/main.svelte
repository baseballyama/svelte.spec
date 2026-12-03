<script module>
	const O = { a: 1 };
	const A = [1, 2];
	const F = () => 1;
</script>

<script>
	const steps = [{ foo: undefined, camelBar: false }, { foo: F, camelBar: null }];
	let i = $state(0);
	const v = $derived(steps[i]);
</script>

<button onclick={() => i++}>next</button>
<ffd-el-003 foo={v.foo} camelBar={v.camelBar}></ffd-el-003>
