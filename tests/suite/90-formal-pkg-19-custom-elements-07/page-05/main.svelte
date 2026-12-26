<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw(a1);
	let s1 = $state.raw(false);
	const define = [
		() => customElements.define('x-f1907page05-a', class extends (class extends HTMLElement {
			ONbar() {}
		}) {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			set onfoo(v) { console.log('onfoo=' + code(v)); console.log('onfoo=' + code(s1)); }
			set baz(v) { console.log('baz=' + code(v)); }
		}),
		() => customElements.define('x-f1907page05-b', class extends (class extends HTMLButtonElement {
			set ONbar(v) { console.log('ONbar=' + code(v)); }
		}) {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			set fooBar(v) { console.log('fooBar=' + code(v)); }
			set onfoo(v) { console.log('onfoo=' + code(v)); }
			set baz(v) { console.log('baz=' + code(v)); }
		}, { extends: 'button' })
	];
	define[0]();
	define[1]();
</script>

<script>
	export const steps = [
		() => { s0 = o1; s1 = true; },
		() => { s0 = ""; s1 = ""; },
		() => { s0 = ""; s1 = ""; },
		() => { s0 = f2; s1 = 0; },
		() => { s0 = true; s1 = o1; },
		() => { s0 = 0; s1 = ""; },
		(els) => els[1].dispatchEvent(new Event('foo', { bubbles: true, composed: true })),
		(els) => els[2].dispatchEvent(new Event('foo', { bubbles: true, composed: true })),
	];
	export { code };
</script>

<x-f1907page05-a Bar="p{s0}" foo={s0} fooBar={s1}></x-f1907page05-a>
<button is="x-f1907page05-b" foo={s1} Bar="x" onfoo={() => console.log('call h1')}></button>
<x-f1907page05-c fooBar="p{s1}" onfoo={() => console.log('call h2')} Bar={s0}></x-f1907page05-c>
