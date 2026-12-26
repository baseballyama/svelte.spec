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
	let s1 = $state.raw("p");
	const define = [
		() => customElements.define('x-f1907untracked-a', class extends HTMLElement {
			set foo(v) { console.log('foo=' + code(v)); console.log('foo=' + code($effect.tracking())); console.log('foo=' + code(s1)); }
			set trk(v) { console.log('trk=' + code(v)); console.log('trk=' + code($effect.tracking())); }
		})
	];
	define[0]();
</script>

<script>
	export const steps = [
		() => { s0 = 1; s1 = "q"; },
		() => { s0 = 2; s1 = "q"; },
		() => { s0 = 2; s1 = "r"; },
		() => { s0 = 3; s1 = "t"; },
	];
	export { code };
</script>

<x-f1907untracked-a foo={s0} trk={$effect.tracking()} bar={s1}></x-f1907untracked-a>
