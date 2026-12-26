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
	let s1 = $state.raw(0);
	const define = [
		() => customElements.define('x-f1907page02-a', class extends HTMLElement {
			get foo() { return 'got'; }
		}),
		() => customElements.define('x-f1907page02-b', class extends (class extends HTMLButtonElement {
			set Bar(v) { console.log('Bar=' + code(v)); console.log('Bar=' + code(s1)); }
			set onfoo(v) { console.log('onfoo=' + code(v)); }
			set baz(v) { console.log('baz=' + code(v)); console.log('baz=' + code($effect.tracking())); console.log('baz=' + code(s0)); }
		}) {
		}, { extends: 'button' })
	];
</script>

<script>
	export const steps = [
		() => define[0](),
		() => { s0 = o2; s1 = o1; },
		() => { s0 = false; s1 = o2; },
		() => { s0 = 7; s1 = "b"; },
		() => { s0 = "b"; s1 = false; },
		() => { s0 = f2; s1 = "a"; },
		() => { s0 = o1; s1 = null; },
	];
	export { code };
</script>

<x-f1907page02-a baz={s1} fooBar="p{s0}" ONbar={s1} data-x={s0}></x-f1907page02-a>
<button is="x-f1907page02-b" baz={s1} data-x="x" foo={s1}></button>
