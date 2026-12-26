<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw(undefined);
	let s1 = $state.raw(o1);
	const define = [
		() => customElements.define('x-f1907isexpression-b', class extends HTMLButtonElement {
			set foo(v) { console.log('foo=' + code(v)); }
		}, { extends: 'button' })
	];
</script>

<script>
	export const steps = [
		() => { s0 = "x-f1907isexpression-b"; s1 = "a"; },
		() => { s0 = "x-f1907isexpression-b"; s1 = o1; },
		() => define[0](),
		() => { s0 = "x-f1907isexpression-b"; s1 = o2; },
		() => { s0 = "x-f1907isexpression-none"; s1 = a1; },
		() => { s0 = "x-f1907isexpression-none"; s1 = o1; },
		() => { s0 = "x-f1907isexpression-b"; s1 = f1; },
		() => { s0 = null; s1 = o2; },
	];
	export { code };
</script>

<x-f1907isexpression-u foo={s1} is={s0} bar={s1}></x-f1907isexpression-u>
