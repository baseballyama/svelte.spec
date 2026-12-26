<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	const define = () => customElements.define('x-f1907spread02-s', class extends (class extends HTMLElement {
			set foo(v) { console.log('foo=' + code(v)); }
		}) {
			set bar(v) { console.log('bar=' + code(v)); }
			set baz(v) { console.log('baz=' + code(v)); }
		});
</script>

<script>
	let props = $state.raw({ "foo": a1, "bar": "b", "data-y": true, "baz": a1 });
	export const steps = [
		() => { props = { "foo": "", "baz": "" }; },
		() => { props = { "foo": f1, "bar": "", "data-y": undefined }; },
		() => { define(); props = { "foo": 7, "data-y": 7, "baz": o1 }; },
		() => { props = { "data-y": 7, "baz": o2 }; },
		() => { props = { "foo": "a", "bar": "", "baz": null }; },
		() => { props = { "foo": false, "bar": "a", "baz": false }; },
	];
</script>

<x-f1907spread02-s {...props}></x-f1907spread02-s>
