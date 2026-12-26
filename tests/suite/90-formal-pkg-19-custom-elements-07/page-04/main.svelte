<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw(null);
	let s1 = $state.raw(f1);
	const define = [
		() => customElements.define('x-f1907page04-a', class extends HTMLElement {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			set fooBar(v) { console.log('fooBar=' + code(v)); console.log('fooBar=' + code(s1)); }
			get Bar() { return 'got'; }
			get onfoo() { return 'got'; }
			ONbar() {}
		}),
		() => customElements.define('x-f1907page04-b', class extends (class extends HTMLButtonElement {
			foo() {}
		}) {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			fooBar() {}
			Bar() {}
			set onfoo(v) { console.log('onfoo=' + code(v)); console.log('onfoo=' + code($effect.tracking())); }
			set ONbar(v) { console.log('ONbar=' + code(v)); }
		}, { extends: 'button' }),
		() => customElements.define('x-f1907page04-c', class extends HTMLElement {
			set foo(v) { console.log('foo=' + code(v)); console.log('foo=' + code($effect.tracking())); }
			set fooBar(v) { console.log('fooBar=' + code(v)); console.log('fooBar=' + code($effect.tracking())); console.log('fooBar=' + code(s0)); }
			set Bar(v) { console.log('Bar=' + code(v)); console.log('Bar=' + code($effect.tracking())); console.log('Bar=' + code(s0)); }
		})
	];
	define[0]();
	define[1]();
</script>

<script>
	export const steps = [
		() => define[2](),
		() => { s0 = f2; s1 = undefined; },
		() => { s0 = "b"; s1 = 0; },
		() => { s0 = ""; s1 = o2; },
		() => { s0 = f2; s1 = false; },
		() => { s0 = "a"; s1 = f2; },
		() => { s0 = undefined; s1 = 7; },
	];
	export { code };
</script>

<x-f1907page04-a baz="x"></x-f1907page04-a>
<button is="x-f1907page04-b" Bar fooBar={s1}></button>
