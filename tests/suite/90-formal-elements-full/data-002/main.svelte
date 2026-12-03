<script module>
	const O = { a: 1 };
	const A = [1, 2];
	const F = () => 1;
	if (!customElements.get('ffd-el-002')) {
		customElements.define('ffd-el-002', class extends HTMLElement {

		});
	}
</script>

<script>
	const steps = [{ foo: undefined }, { foo: "x" }, { foo: O }];
	let i = $state(0);
	const v = $derived(steps[i]);
</script>

<button onclick={() => i++}>next</button>
<ffd-el-002 foo={v.foo}></ffd-el-002>
