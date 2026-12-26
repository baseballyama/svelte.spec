<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	const define = () => customElements.define('x-f1907spreaddefined-s', class extends HTMLElement {
			set foo(v) { console.log('foo=' + code(v)); }
		});
	define();
</script>

<script>
	let props = $state.raw({ "foo": undefined, "bar": undefined });
	export const steps = [
		() => { props = { "foo": "a", "bar": "a" }; },
		() => { props = { "foo": o1, "bar": o1 }; },
		() => { props = { "foo": o1, "bar": o1 }; },
		() => { props = { "foo": f1, "bar": f1 }; },
		() => { props = { "foo": f2, "bar": f2 }; },
		() => { props = {  }; },
		() => { props = { "foo": 5, "bar": 5 }; },
		() => { props = { "foo": undefined, "bar": undefined }; },
		() => { props = { "foo": false, "bar": false }; },
		() => { props = { "foo": null, "bar": null }; },
		() => { props = { "foo": a1, "bar": a1 }; },
	];
</script>

<x-f1907spreaddefined-s {...props}></x-f1907spreaddefined-s>
