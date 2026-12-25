<svelte:options customElement={{ tag: 'ce-f-p1903-host-000', props: { extra: { reflect: true }, fooBar: { attribute: "data-foobar", type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { extra = $bindable("x"), fooBar, a = $bindable(3), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'extra') extra = value;
		if (name === 'fooBar') fooBar = value;
		if (name === 'a') a = value;
	}
</script>

<i>{id}</i><p>{'extra=' + show(extra) + '|' + 'fooBar=' + show(fooBar) + '|' + 'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
