<svelte:options customElement={{ tag: 'ce-f-p1903-host-004', props: { flag: { reflect: true }, fooBar: { reflect: true, type: "Boolean" }, Äb: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","foobar"];
</script>

<script>
	let { flag = "x", fooBar = $bindable(), Äb, a = $bindable(true), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'flag') flag = value;
		if (name === 'fooBar') fooBar = value;
		if (name === 'Äb') Äb = value;
		if (name === 'a') a = value;
	}
</script>

<i>{id}</i><p>{'flag=' + show(flag) + '|' + 'fooBar=' + show(fooBar) + '|' + 'Äb=' + show(Äb) + '|' + 'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
