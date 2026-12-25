<svelte:options customElement={{ tag: 'ce-f-p1903-type-json', props: { list: { type: "Array" }, obj: { type: "Object" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { list = 1, obj, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'list') list = value;
		if (name === 'obj') obj = value;
	}
</script>

<i>{id}</i><p>{'list=' + show(list) + '|' + 'obj=' + show(obj)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
