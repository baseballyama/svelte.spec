<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	const define = () => customElements.define('x-f1907spread01-s', class extends (class extends HTMLElement {
			set foo(v) { console.log('foo=' + code(v)); }
			set bar(v) { console.log('bar=' + code(v)); }
		}) {
		});
	define();
</script>

<script>
	let props = $state.raw({ "foo": null, "baz": o1 });
	export const steps = [
		() => { props = { "foo": a1, "bar": a1, "data-y": f2, "baz": null }; },
		() => { props = { "foo": a1, "bar": null, "data-y": a1, "baz": o1 }; },
		() => { props = { "foo": o1, "bar": f1, "data-y": 7, "baz": false }; },
		() => { props = { "foo": o2, "bar": 7, "data-y": null }; },
		() => { props = { "foo": null, "bar": false, "data-y": o1 }; },
		() => { props = { "foo": "a", "data-y": o2, "baz": undefined }; },
	];
</script>

<x-f1907spread01-s {...props}></x-f1907spread01-s>
