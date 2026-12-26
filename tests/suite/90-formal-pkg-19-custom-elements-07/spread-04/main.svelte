<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	const define = () => customElements.define('x-f1907spread04-s', class extends (class extends HTMLElement {
			set foo(v) { console.log('foo=' + code(v)); }
			set baz(v) { console.log('baz=' + code(v)); }
		}) {
			set foo(v) { console.log('foo=' + code(v)); }
		});
	define();
</script>

<script>
	let props = $state.raw({ "foo": "b", "bar": false, "data-y": o1, "baz": null });
	export const steps = [
		() => { props = { "foo": "", "bar": false, "data-y": undefined, "baz": "" }; },
		() => { props = { "foo": f1, "baz": false }; },
		() => { props = { "bar": "", "data-y": o2, "baz": 7 }; },
		() => { props = { "foo": f2, "bar": o1, "baz": o2 }; },
		() => { props = { "bar": o1, "data-y": "a", "baz": "a" }; },
		() => { props = { "foo": o1, "bar": "b", "data-y": 7, "baz": 0 }; },
	];
</script>

<x-f1907spread04-s {...props}></x-f1907spread04-s>
