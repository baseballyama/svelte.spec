<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw(f1);
	let s1 = $state.raw(o2);
	const define = [
		() => customElements.define('x-f1907page06-a', class extends (class extends HTMLElement {
			set fooBar(v) { console.log('fooBar=' + code(v)); console.log('fooBar=' + code($effect.tracking())); console.log('fooBar=' + code(s0)); }
			set onfoo(v) { console.log('onfoo=' + code(v)); }
		}) {
			set foo(v) { console.log('foo=' + code(v)); console.log('foo=' + code($effect.tracking())); console.log('foo=' + code(s0)); }
			set Bar(v) { console.log('Bar=' + code(v)); }
			ONbar() {}
		}),
		() => customElements.define('x-f1907page06-b', class extends (class extends HTMLButtonElement {
		}) {
			get foo() { return 'got'; }
			get onfoo() { return 'got'; }
			set ONbar(v) { console.log('ONbar=' + code(v)); console.log('ONbar=' + code(s1)); }
		}, { extends: 'button' }),
		() => customElements.define('x-f1907page06-c', class extends (class extends HTMLElement {
			set foo(v) { console.log('foo=' + code(v)); console.log('foo=' + code($effect.tracking())); console.log('foo=' + code(s0)); }
			set Bar(v) { console.log('Bar=' + code(v)); }
		}) {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			set fooBar(v) { console.log('fooBar=' + code(v)); console.log('fooBar=' + code($effect.tracking())); }
			set onfoo(v) { console.log('onfoo=' + code(v)); console.log('onfoo=' + code($effect.tracking())); console.log('onfoo=' + code(s0)); }
			baz() {}
		})
	];
	define[2]();
</script>

<script>
	export const steps = [
		() => { s0 = f2; s1 = 7; },
		() => { s0 = false; s1 = false; },
		() => { s0 = ""; s1 = 0; },
		() => define[0](),
		() => { s0 = "a"; s1 = undefined; },
		() => define[1](),
		() => { s0 = o1; s1 = o1; },
		() => { s0 = false; s1 = "a"; },
		(els) => els[0].dispatchEvent(new Event('foo', { bubbles: true, composed: true })),
		(els) => els[1].dispatchEvent(new Event('foo', { bubbles: true, composed: true })),
	];
	export { code };
</script>

<x-f1907page06-a ONbar={s1} onfoo={() => console.log('call h0')} baz={s1} fooBar={s0}></x-f1907page06-a>
<button is="x-f1907page06-b" onfoo={() => console.log('call h1')} fooBar={s0} foo={s1}></button>
<x-f1907page06-c fooBar={s1} data-x={s0} Bar={s1}></x-f1907page06-c>
