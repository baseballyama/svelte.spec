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
	let s1 = $state.raw(7);
	const define = [
		() => customElements.define('x-f1907page08-a', class extends HTMLElement {
			set Bar(v) { console.log('Bar=' + code(v)); console.log('Bar=' + code(s1)); }
			set ONbar(v) { console.log('ONbar=' + code(v)); }
		}),
		() => customElements.define('x-f1907page08-b', class extends (class extends HTMLButtonElement {
			set ONbar(v) { console.log('ONbar=' + code(v)); }
			set baz(v) { console.log('baz=' + code(v)); }
		}) {
			set fooBar(v) { console.log('fooBar=' + code(v)); console.log('fooBar=' + code($effect.tracking())); }
			set Bar(v) { console.log('Bar=' + code(v)); console.log('Bar=' + code($effect.tracking())); }
		}, { extends: 'button' }),
		() => customElements.define('x-f1907page08-c', class extends (class extends HTMLElement {
			get foo() { return 'got'; }
			set ONbar(v) { console.log('ONbar=' + code(v)); }
		}) {
			set fooBar(v) { console.log('fooBar=' + code(v)); }
			Bar() {}
			set baz(v) { console.log('baz=' + code(v)); console.log('baz=' + code($effect.tracking())); }
		})
	];
</script>

<script>
	export const steps = [
		() => { s0 = undefined; s1 = "a"; },
		() => { s0 = 7; s1 = 0; },
		() => define[0](),
		() => { s0 = o1; s1 = f1; },
		() => { s0 = 7; s1 = undefined; },
		() => { s0 = a1; s1 = o1; },
		() => { s0 = true; s1 = 0; },
		(els) => els[0].dispatchEvent(new Event('foo', { bubbles: true, composed: true })),
	];
	export { code };
</script>

<x-f1907page08-a baz={s0} onfoo={() => console.log('call h0')} data-x></x-f1907page08-a>
<button is="x-f1907page08-b" foo={s0} fooBar={s1}></button>
<x-f1907page08-c baz foo fooBar={s0}></x-f1907page08-c>
