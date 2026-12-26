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
	const define = [
		() => customElements.define('x-f1907setters-a', class extends (class extends HTMLElement {
			set inh(v) { console.log('inh=' + code(v)); }
		}) {
			constructor() { super(); Object.defineProperty(this, 'own', { configurable: true, set(v) { console.log('own=' + code(v)); } }); }
			set fooBar(v) { console.log('fooBar=' + code(v)); }
			set foobar2(v) { console.log('foobar2=' + code(v)); }
		})
	];
	define[0]();
</script>

<script>
	export const steps = [
		() => { s0 = "a"; },
		() => { s0 = o1; },
		() => { s0 = o2; },
		() => { s0 = f1; },
		() => { s0 = null; },
		() => { s0 = 5; },
		() => { s0 = undefined; },
		() => { s0 = false; },
		() => { s0 = a1; },
		() => { s0 = ""; },
	];
	export { code };
</script>

<x-f1907setters-a fooBar={s0} foobar2="x" inh={s0} own={s0}></x-f1907setters-a>
