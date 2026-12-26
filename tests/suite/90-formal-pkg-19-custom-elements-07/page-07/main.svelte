<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw(0);
	let s1 = $state.raw(o1);
	const define = [
		() => customElements.define('x-f1907page07-a', class extends (class extends HTMLElement {
		}) {
			set foo(v) { console.log('foo=' + code(v)); }
			set fooBar(v) { console.log('fooBar=' + code(v)); console.log('fooBar=' + code($effect.tracking())); }
			set Bar(v) { console.log('Bar=' + code(v)); console.log('Bar=' + code($effect.tracking())); }
			set baz(v) { console.log('baz=' + code(v)); console.log('baz=' + code($effect.tracking())); }
		}),
		() => customElements.define('x-f1907page07-b', class extends HTMLButtonElement {
			onfoo() {}
			get ONbar() { return 'got'; }
		}, { extends: 'button' })
	];
</script>

<script>
	export const steps = [
		() => { s0 = 7; s1 = a1; },
		() => define[0](),
		() => { s0 = a1; s1 = o2; },
		() => define[1](),
		() => { s0 = o1; s1 = o1; },
		() => { s0 = 7; s1 = a1; },
		() => { s0 = a1; s1 = "a"; },
		() => { s0 = "b"; s1 = 7; },
	];
	export { code };
</script>

<x-f1907page07-a data-x={s1}></x-f1907page07-a>
<button is="x-f1907page07-b" ONbar={s0} baz={s0}></button>
