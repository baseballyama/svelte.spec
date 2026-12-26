<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw(false);
	let s1 = $state.raw("");
	const define = [
		() => customElements.define('x-f1907page09-a', class extends HTMLElement {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			get ONbar() { return 'got'; }
			set baz(v) { console.log('baz=' + code(v)); console.log('baz=' + code(s1)); }
		}),
		() => customElements.define('x-f1907page09-b', class extends HTMLButtonElement {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			set foo(v) { console.log('foo=' + code(v)); console.log('foo=' + code($effect.tracking())); console.log('foo=' + code(s0)); }
			set ONbar(v) { console.log('ONbar=' + code(v)); }
			set baz(v) { console.log('baz=' + code(v)); console.log('baz=' + code($effect.tracking())); console.log('baz=' + code(s0)); }
		}, { extends: 'button' }),
		() => customElements.define('x-f1907page09-c', class extends (class extends HTMLElement {
			set onfoo(v) { console.log('onfoo=' + code(v)); console.log('onfoo=' + code(s1)); }
			get baz() { return 'got'; }
		}) {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			get Bar() { return 'got'; }
			set ONbar(v) { console.log('ONbar=' + code(v)); console.log('ONbar=' + code(s1)); }
		})
	];
	define[0]();
	define[1]();
	define[2]();
</script>

<script>
	export const steps = [
		() => { s0 = o1; s1 = a1; },
		() => { s0 = null; s1 = o2; },
		() => { s0 = null; s1 = undefined; },
		() => { s0 = "b"; s1 = null; },
		() => { s0 = undefined; s1 = a1; },
		() => { s0 = false; s1 = f2; },
		(els) => els[1].dispatchEvent(new Event('foo', { bubbles: true, composed: true })),
	];
	export { code };
</script>

<x-f1907page09-a Bar={s0} foo ONbar={s0}></x-f1907page09-a>
<button is="x-f1907page09-b" onfoo={() => console.log('call h1')} fooBar={s1} ONbar={s0}></button>
<x-f1907page09-c foo={s1} data-x="p{s0}"></x-f1907page09-c>
