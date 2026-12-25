<svelte:options customElement={{ tag: 'ce-f-p1903-attributes-stored-first', props: { foo: { attribute: "data-foo", type: "Number" }, bar: { type: "Number" }, baz: { attribute: "z", type: "Boolean" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-foo"];
</script>

<script>
	let { foo, bar, baz, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'foo') foo = value;
		if (name === 'bar') bar = value;
		if (name === 'baz') baz = value;
	}
</script>

<i>{id}</i><p>{'foo=' + show(foo) + '|' + 'bar=' + show(bar) + '|' + 'baz=' + show(baz)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
