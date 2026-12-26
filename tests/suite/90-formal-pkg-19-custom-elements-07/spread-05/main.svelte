<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	const define = () => customElements.define('x-f1907spread05-s', class extends (class extends HTMLElement {
		}) {
			set bar(v) { console.log('bar=' + code(v)); }
			set baz(v) { console.log('baz=' + code(v)); }
		});
	define();
</script>

<script>
	let props = $state.raw({ "bar": 0, "baz": "" });
	export const steps = [
		() => { props = { "foo": 0, "bar": false, "data-y": o1 }; },
		() => { props = { "foo": false }; },
		() => { props = { "bar": f1 }; },
		() => { props = { "foo": "a", "data-y": false }; },
		() => { props = {  }; },
		() => { props = { "bar": f2, "data-y": "a" }; },
	];
</script>

<x-f1907spread05-s {...props}></x-f1907spread05-s>
