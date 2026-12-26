<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	const define = () => customElements.define('x-f1907spread03-s', class extends (class extends HTMLElement {
		}) {
			set foo(v) { console.log('foo=' + code(v)); }
			set bar(v) { console.log('bar=' + code(v)); }
		});
	define();
</script>

<script>
	let props = $state.raw({ "foo": 7, "bar": "b", "data-y": false });
	export const steps = [
		() => { props = { "foo": "", "data-y": true }; },
		() => { props = { "bar": f1, "data-y": 0, "baz": false }; },
		() => { props = { "foo": "", "bar": false, "data-y": f2, "baz": false }; },
		() => { props = { "bar": false, "data-y": f1 }; },
		() => { props = { "baz": 7 }; },
		() => { props = { "bar": o1, "data-y": f1, "baz": true }; },
	];
</script>

<x-f1907spread03-s {...props}></x-f1907spread03-s>
