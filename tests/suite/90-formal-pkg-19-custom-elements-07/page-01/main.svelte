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
		() => customElements.define('x-f1907page01-a', class extends (class extends HTMLElement {
		}) {
			get fooBar() { return 'got'; }
			set onfoo(v) { console.log('onfoo=' + code(v)); }
			set ONbar(v) { console.log('ONbar=' + code(v)); }
			get baz() { return 'got'; }
		}),
		() => customElements.define('x-f1907page01-b', class extends HTMLButtonElement {
			set fooBar(v) { console.log('fooBar=' + code(v)); console.log('fooBar=' + code($effect.tracking())); console.log('fooBar=' + code(s0)); }
			Bar() {}
			get ONbar() { return 'got'; }
		}, { extends: 'button' }),
		() => customElements.define('x-f1907page01-c', class extends HTMLElement {
			set ONbar(v) { console.log('ONbar=' + code(v)); }
			set baz(v) { console.log('baz=' + code(v)); }
		})
	];
</script>

<script>
	export const steps = [
		() => { s0 = undefined; s1 = f2; },
		() => { s0 = f2; s1 = 7; },
		() => define[0](),
		() => { s0 = "a"; s1 = a1; },
		() => { s0 = "b"; s1 = false; },
		() => define[1](),
		() => { s0 = o1; s1 = false; },
		() => { s0 = undefined; s1 = undefined; },
		(els) => els[2].dispatchEvent(new Event('foo', { bubbles: true, composed: true })),
	];
	export { code };
</script>

<x-f1907page01-a Bar={s1} foo={s1}></x-f1907page01-a>
<button is="x-f1907page01-b" Bar={s1} ONbar="p{s1}"></button>
<x-f1907page01-c data-x={s0} Bar={s0} onfoo={() => console.log('call h2')}></x-f1907page01-c>
