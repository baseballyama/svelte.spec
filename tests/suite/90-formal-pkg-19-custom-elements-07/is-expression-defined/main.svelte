<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw("x-f1907isexpressiondefined-none");
	let s1 = $state.raw("a");
	const define = [
		() => customElements.define('x-f1907isexpressiondefined-a', class extends HTMLElement {
			set foo(v) { console.log('foo=' + code(v)); }
		})
	];
	define[0]();
</script>

<script>
	export const steps = [
		() => { s0 = "x-f1907isexpressiondefined-none"; s1 = o1; },
		() => { s0 = "x-f1907isexpressiondefined-none"; s1 = 5; },
		() => { s0 = null; s1 = "b"; },
		() => { s0 = null; s1 = o2; },
		() => { s0 = "x-f1907isexpressiondefined-other"; s1 = null; },
		() => { s0 = "x-f1907isexpressiondefined-other"; s1 = true; },
		() => { s0 = undefined; s1 = f1; },
		() => { s0 = ""; s1 = o1; },
		() => { s0 = "x-f1907isexpressiondefined-none"; s1 = o2; },
		() => { s0 = ""; s1 = "c"; },
	];
	export { code };
</script>

<x-f1907isexpressiondefined-a is={s0} foo={s1} bar={s1}></x-f1907isexpressiondefined-a>
