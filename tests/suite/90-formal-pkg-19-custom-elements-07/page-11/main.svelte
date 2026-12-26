<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw("");
	let s1 = $state.raw(f2);
	const define = [
		() => customElements.define('x-f1907page11-a', class extends HTMLElement {
			set Bar(v) { console.log('Bar=' + code(v)); }
			get ONbar() { return 'got'; }
			set baz(v) { console.log('baz=' + code(v)); }
		}),
		() => customElements.define('x-f1907page11-b', class extends (class extends HTMLButtonElement {
			set fooBar(v) { console.log('fooBar=' + code(v)); console.log('fooBar=' + code($effect.tracking())); console.log('fooBar=' + code(s0)); }
		}) {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			get foo() { return 'got'; }
			set Bar(v) { console.log('Bar=' + code(v)); console.log('Bar=' + code($effect.tracking())); console.log('Bar=' + code(s0)); }
			set onfoo(v) { console.log('onfoo=' + code(v)); console.log('onfoo=' + code($effect.tracking())); }
			set baz(v) { console.log('baz=' + code(v)); console.log('baz=' + code($effect.tracking())); console.log('baz=' + code(s0)); }
		}, { extends: 'button' }),
		() => customElements.define('x-f1907page11-c', class extends HTMLElement {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			fooBar() {}
			set onfoo(v) { console.log('onfoo=' + code(v)); }
			ONbar() {}
		})
	];
	define[1]();
	define[2]();
</script>

<script>
	export const steps = [
		() => define[0](),
		() => { s0 = o2; s1 = null; },
		() => { s0 = ""; s1 = o2; },
		() => { s0 = f2; s1 = o1; },
		() => { s0 = "b"; s1 = 0; },
		() => { s0 = 0; s1 = f2; },
		() => { s0 = 0; s1 = true; },
		(els) => els[1].dispatchEvent(new Event('foo', { bubbles: true, composed: true })),
	];
	export { code };
</script>

<x-f1907page11-a Bar foo={s1} data-x="x"></x-f1907page11-a>
<button is="x-f1907page11-b" foo="p{s0}" onfoo={() => console.log('call h1')} ONbar></button>
<x-f1907page11-c foo={s1} data-x></x-f1907page11-c>
