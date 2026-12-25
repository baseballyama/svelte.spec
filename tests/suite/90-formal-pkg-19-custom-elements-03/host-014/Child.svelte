<svelte:options customElement={{ tag: 'ce-f-p1903-host-014', props: { list: { attribute: "data-list", type: "Boolean" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["foobar"];
</script>

<script>
	let { list, fooBar = $bindable(3), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'list') list = value;
		if (name === 'fooBar') fooBar = value;
	}
</script>

<i>{id}</i><p>{'list=' + show(list) + '|' + 'fooBar=' + show(fooBar)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
