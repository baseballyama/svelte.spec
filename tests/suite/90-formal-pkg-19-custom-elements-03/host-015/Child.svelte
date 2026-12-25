<svelte:options customElement={{ tag: 'ce-f-p1903-host-015', props: { flag: { reflect: true, type: "String" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { flag = $bindable(), Äb = $bindable("x"), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'flag') flag = value;
		if (name === 'Äb') Äb = value;
	}
</script>

<i>{id}</i><p>{'flag=' + show(flag) + '|' + 'Äb=' + show(Äb)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
