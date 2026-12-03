<script module>
	const O = { a: 1 };
	const A = [1, 2];
	const F = () => 1;
	if (!customElements.get('ffd-el-000')) {
		customElements.define('ffd-el-000', class extends HTMLElement {
		set foo(v) {
			this._foo = v;
		}
		get foo() {
			return this._foo;
		}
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
	const steps = [{ foo: undefined, baz: true }, { foo: null, baz: O }, { foo: F, baz: undefined }];
	let i = $state(0);
	const v = $derived(steps[i]);
</script>

<button onclick={() => i++}>next</button>
<ffd-el-000 {...v}></ffd-el-000>
