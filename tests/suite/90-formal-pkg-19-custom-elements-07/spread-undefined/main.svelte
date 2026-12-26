<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
</script>

<script>
	let props = $state.raw({ "foo": o1, "bar": o1 });
	export const steps = [
		() => { props = { "foo": "a", "bar": "a" }; },
		() => { props = { "foo": f1, "bar": f1 }; },
		() => { props = { "foo": "b", "bar": "b" }; },
		() => { props = {  }; },
		() => { props = { "foo": f1, "bar": f1 }; },
		() => { props = { "foo": o2, "bar": o2 }; },
		() => { props = { "foo": null, "bar": null }; },
		() => { props = { "foo": true, "bar": true }; },
		() => { props = { "foo": undefined, "bar": undefined }; },
		() => { props = { "foo": false, "bar": false }; },
	];
</script>

<x-f1907spreadundefined-s {...props}></x-f1907spreadundefined-s>
