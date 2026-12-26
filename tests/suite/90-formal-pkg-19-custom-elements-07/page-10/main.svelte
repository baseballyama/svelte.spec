<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw(7);
	let s1 = $state.raw(null);
	const define = [
		() => customElements.define('x-f1907page10-a', class extends (class extends HTMLElement {
			set fooBar(v) { console.log('fooBar=' + code(v)); }
		}) {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			set foo(v) { console.log('foo=' + code(v)); console.log('foo=' + code(s1)); }
			set Bar(v) { console.log('Bar=' + code(v)); }
			set onfoo(v) { console.log('onfoo=' + code(v)); }
		}),
		() => customElements.define('x-f1907page10-b', class extends (class extends HTMLButtonElement {
			set Bar(v) { console.log('Bar=' + code(v)); }
			set baz(v) { console.log('baz=' + code(v)); console.log('baz=' + code($effect.tracking())); console.log('baz=' + code(s0)); }
		}) {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			set foo(v) { console.log('foo=' + code(v)); console.log('foo=' + code($effect.tracking())); console.log('foo=' + code(s0)); }
			set ONbar(v) { console.log('ONbar=' + code(v)); }
		}, { extends: 'button' }),
		() => customElements.define('x-f1907page10-c', class extends HTMLElement {
			get fooBar() { return 'got'; }
			set baz(v) { console.log('baz=' + code(v)); console.log('baz=' + code(s1)); }
		})
	];
	define[0]();
	define[1]();
</script>

<script>
	export const steps = [
		() => { s0 = "a"; s1 = true; },
		() => { s0 = false; s1 = o1; },
		() => define[2](),
		() => { s0 = a1; s1 = f2; },
		() => { s0 = 0; s1 = null; },
		() => { s0 = false; s1 = f1; },
		() => { s0 = a1; s1 = a1; },
	];
	export { code };
</script>

<x-f1907page10-a ONbar={s0} baz></x-f1907page10-a>
<button is="x-f1907page10-b" ONbar="x" Bar={s1} fooBar="x"></button>
<x-f1907page10-c ONbar={s1} Bar={s0}></x-f1907page10-c>
