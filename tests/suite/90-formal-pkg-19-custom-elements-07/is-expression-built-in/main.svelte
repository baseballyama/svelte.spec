<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw("x-f1907isexpressionbuiltin-b");
	let s1 = $state.raw(o1);
	const define = [
		() => customElements.define('x-f1907isexpressionbuiltin-b', class extends HTMLButtonElement {
			set foo(v) { console.log('foo=' + code(v)); }
		}, { extends: 'button' })
	];
	define[0]();
</script>

<script>
	export const steps = [
		() => { s0 = "x-f1907isexpressionbuiltin-b"; s1 = "a"; },
		() => { s0 = "x-f1907isexpressionbuiltin-none"; s1 = o2; },
		() => { s0 = "x-f1907isexpressionbuiltin-none"; s1 = "b"; },
		() => { s0 = "x-f1907isexpressionbuiltin-b"; s1 = a1; },
	];
	export { code };
</script>

<button is={s0} foo={s1} lit></button>
