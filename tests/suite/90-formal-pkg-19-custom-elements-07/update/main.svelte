<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw(1);
	let s1 = $state.raw("a");
	const d0 = $derived(s0 % 2);
	const define = [
		() => customElements.define('x-f1907update-a', class extends HTMLElement {
			static observedAttributes = ["bar","baz"];
			attributeChangedCallback(n, o, v) { console.log('attr ' + n + '=' + v); }
			set foo(v) { console.log('foo=' + code(v)); }
			set der(v) { console.log('der=' + code(v)); }
			set txt(v) { console.log('txt=' + code(v)); }
		})
	];
	define[0]();
</script>

<script>
	export const steps = [
		() => { s0 = 3; s1 = "a"; },
		() => { s0 = 4; s1 = "a"; },
		() => { s0 = 4; s1 = "b"; },
		() => { s0 = 4; s1 = "b"; },
		() => { s0 = 5; s1 = null; },
	];
	export { code };
</script>

<x-f1907update-a der={d0} foo={s1} bar={s0} txt="a{s0}-{s1}" baz={d0}></x-f1907update-a>
