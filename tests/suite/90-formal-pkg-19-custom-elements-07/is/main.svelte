<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw(o1);
	const define = [
		() => customElements.define('x-f1907is-b', class extends HTMLButtonElement {
			set labEl(v) { console.log('labEl=' + code(v)); }
		}, { extends: 'button' }),
		() => customElements.define('x-f1907is-c', class extends HTMLDivElement {
			set labEl(v) { console.log('labEl=' + code(v)); }
		}, { extends: 'div' }),
		() => customElements.define('x-f1907is-d', class extends HTMLElement {
			set labEl(v) { console.log('labEl=' + code(v)); }
		})
	];
	define[0]();
	define[2]();
</script>

<script>
	export const steps = [
		() => { s0 = "a"; },
		() => define[1](),
		() => { s0 = "b"; },
		() => { s0 = f1; },
		() => { s0 = null; },
	];
	export { code };
</script>

<button is="x-f1907is-b" labEl={s0} other={s0}></button>
<div is="x-f1907is-c" labEl={s0} other={s0}></div>
<div is="plain" labEl={s0}></div>
<x-f1907is-d is="" labEl={s0} other={s0}></x-f1907is-d>
