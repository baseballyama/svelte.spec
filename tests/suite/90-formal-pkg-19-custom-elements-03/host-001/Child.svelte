<svelte:options customElement={{ tag: 'ce-f-p1903-host-001', props: { ÇaVa: { reflect: true, type: "Number" }, list: { reflect: true } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","foobar","çava"];
</script>

<script>
	let { ÇaVa, list = $bindable("x"), fooBar = $bindable("x"), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'ÇaVa') ÇaVa = value;
		if (name === 'list') list = value;
		if (name === 'fooBar') fooBar = value;
	}
</script>

<i>{id}</i><p>{'ÇaVa=' + show(ÇaVa) + '|' + 'list=' + show(list) + '|' + 'fooBar=' + show(fooBar)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
