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
	let s1 = $state.raw("");
	const define = [
		() => customElements.define('x-f1907page03-a', class extends (class extends HTMLElement {
			set fooBar(v) { console.log('fooBar=' + code(v)); console.log('fooBar=' + code($effect.tracking())); }
		}) {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
		}),
		() => customElements.define('x-f1907page03-b', class extends (class extends HTMLButtonElement {
			set Bar(v) { console.log('Bar=' + code(v)); }
		}) {
			static observedAttributes = ["foo","foobar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			set foo(v) { console.log('foo=' + code(v)); console.log('foo=' + code($effect.tracking())); }
			set ONbar(v) { console.log('ONbar=' + code(v)); console.log('ONbar=' + code($effect.tracking())); console.log('ONbar=' + code(s0)); }
			set baz(v) { console.log('baz=' + code(v)); }
		}, { extends: 'button' })
	];
	define[0]();
	define[1]();
</script>

<script>
	export const steps = [
		() => { s0 = "a"; s1 = o1; },
		() => { s0 = o1; s1 = "b"; },
		() => { s0 = ""; s1 = null; },
		() => { s0 = 7; s1 = f2; },
		() => { s0 = null; s1 = false; },
		() => { s0 = f2; s1 = f2; },
	];
	export { code };
</script>

<x-f1907page03-a fooBar="x"></x-f1907page03-a>
<button is="x-f1907page03-b" data-x={s1} baz={s0}></button>
