<script module>
	const O = { a: 1 };
	const A = [1, 2];
	const F = () => 1;
</script>

<script>
	const steps = [{ foo: "y", baz: 5 }, { foo: null, baz: "x" }, { foo: "y", baz: 5 }];
	let i = $state(0);
	const v = $derived(steps[i]);
</script>

<button onclick={() => i++}>next</button>
<ffd-el-006 {...v}></ffd-el-006>
