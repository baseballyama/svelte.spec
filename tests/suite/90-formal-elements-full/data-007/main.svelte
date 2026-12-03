<script module>
	const O = { a: 1 };
	const A = [1, 2];
	const F = () => 1;
</script>

<script>
	const steps = [{ baz: A }, { baz: "y" }];
	let i = $state(0);
	const v = $derived(steps[i]);
</script>

<button onclick={() => i++}>next</button>
<ffd-el-007 baz={v.baz}></ffd-el-007>
