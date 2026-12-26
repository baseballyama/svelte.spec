<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw("a");
	let s1 = $state.raw(o1);
	const define = [
		() => customElements.define('x-f1907definelater-a', class extends HTMLElement {
			set foo(v) { console.log('foo=' + code(v)); }
			set bar(v) { console.log('bar=' + code(v)); }
		})
	];
</script>

<script>
	export const steps = [
		() => { s0 = "b"; s1 = o2; },
		() => define[0](),
		() => { s0 = o1; s1 = o1; },
		() => { s0 = null; s1 = "c"; },
		() => { s0 = "d"; s1 = null; },
	];
	export { code };
</script>

<x-f1907definelater-a foo={s0} bar={s1} baz={s1}></x-f1907definelater-a>
