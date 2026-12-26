<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	const define = () => customElements.define('x-f1907spread00-s', class extends (class extends HTMLElement {
			set foo(v) { console.log('foo=' + code(v)); }
		}) {
		});
	define();
</script>

<script>
	let props = $state.raw({ "foo": "", "bar": false, "baz": undefined });
	export const steps = [
		() => { props = { "bar": o2, "data-y": 7, "baz": 7 }; },
		() => { props = { "foo": "", "bar": f1, "data-y": "" }; },
		() => { props = { "foo": f2, "bar": 0, "baz": "b" }; },
		() => { props = { "foo": "", "data-y": a1, "baz": o2 }; },
		() => { props = { "foo": f2, "bar": a1, "data-y": undefined, "baz": true }; },
		() => { props = { "foo": undefined, "bar": f1, "data-y": null, "baz": o1 }; },
	];
</script>

<x-f1907spread00-s {...props}></x-f1907spread00-s>
