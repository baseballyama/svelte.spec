<script module>
	const O = { a: 1 };
	const A = [1, 2];
	const F = () => 1;
</script>

<script>
	const steps = [{ bar: 5, foo: true }, { bar: "y", foo: "x" }];
	let i = $state(0);
	const v = $derived(steps[i]);
</script>

<button onclick={() => i++}>next</button>
<ffd-el-004 {...v}></ffd-el-004>
