<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw(true);
	let s1 = $state.raw(o2);
	const define = [
		() => customElements.define('x-f1907page00-a', class extends HTMLElement {
			set fooBar(v) { console.log('fooBar=' + code(v)); console.log('fooBar=' + code($effect.tracking())); console.log('fooBar=' + code(s0)); }
			onfoo() {}
			set baz(v) { console.log('baz=' + code(v)); }
		}),
		() => customElements.define('x-f1907page00-b', class extends HTMLButtonElement {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			set fooBar(v) { console.log('fooBar=' + code(v)); console.log('fooBar=' + code($effect.tracking())); }
			set Bar(v) { console.log('Bar=' + code(v)); console.log('Bar=' + code($effect.tracking())); console.log('Bar=' + code(s0)); }
		}, { extends: 'button' })
	];
	define[1]();
</script>

<script>
	export const steps = [
		() => define[0](),
		() => { s0 = o2; s1 = f1; },
		() => { s0 = undefined; s1 = "b"; },
		() => { s0 = f1; s1 = f1; },
		() => { s0 = a1; s1 = undefined; },
		() => { s0 = o2; s1 = undefined; },
		() => { s0 = 0; s1 = 7; },
	];
	export { code };
</script>

<x-f1907page00-a Bar={s1} fooBar={s1} foo={s0}></x-f1907page00-a>
<button is="x-f1907page00-b" baz={s1} ONbar={s1}></button>
<x-f1907page00-c fooBar foo="p{s1}" baz={s0}></x-f1907page00-c>
