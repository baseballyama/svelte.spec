<svelte:options customElement={{ tag: 'ce-f-p1904-reflect-json', props: { list: { reflect: true, type: "Array" }, data: { attribute: "data-o", reflect: true, type: "Object" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { list, data = $bindable(), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'list') list = value;
		if (name === 'data') data = value;
	}
</script>

<i>{id}</i><p>{'list=' + show(list) + '|' + 'data=' + show(data)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
