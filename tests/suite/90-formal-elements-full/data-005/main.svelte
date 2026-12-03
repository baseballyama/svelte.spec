<script module>
	const O = { a: 1 };
	const A = [1, 2];
	const F = () => 1;
	if (!customElements.get('ffd-el-005')) {
		customElements.define('ffd-el-005', class extends HTMLElement {
		set baz(v) {
			this._baz = v;
		}
		get baz() {
			return this._baz;
		}
		});
	}
</script>

<script>
	const steps = [{ baz: null }, { baz: F }, { baz: true }, { baz: true }];
	let i = $state(0);
	const v = $derived(steps[i]);
</script>

<button onclick={() => i++}>next</button>
<ffd-el-005 {...v}></ffd-el-005>
