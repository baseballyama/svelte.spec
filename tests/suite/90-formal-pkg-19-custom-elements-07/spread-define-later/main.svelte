<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	const define = () => customElements.define('x-f1907spreaddefinelater-s', class extends HTMLElement {
			set foo(v) { console.log('foo=' + code(v)); }
		});
</script>

<script>
	let props = $state.raw({ "foo": o1, "bar": o1 });
	export const steps = [
		() => { props = { "foo": "a", "bar": "a" }; },
		() => { define(); props = { "foo": o2, "bar": o2 }; },
		() => { props = { "foo": f1, "bar": f1 }; },
		() => { props = { "foo": "b", "bar": "b" }; },
		() => { props = {  }; },
	];
</script>

<x-f1907spreaddefinelater-s {...props}></x-f1907spreaddefinelater-s>
