<svelte:options customElement={{ tag: 'ce-f-p1903-host-002', props: { extra: { type: "Number" }, a: { type: "Number" }, flag: { reflect: true, type: "Boolean" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["çava"];
</script>

<script>
	let { extra = $bindable(true), a = false, flag = true, ÇaVa = $bindable(3), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'extra') extra = value;
		if (name === 'a') a = value;
		if (name === 'flag') flag = value;
		if (name === 'ÇaVa') ÇaVa = value;
	}
</script>

<i>{id}</i><p>{'extra=' + show(extra) + '|' + 'a=' + show(a) + '|' + 'flag=' + show(flag) + '|' + 'ÇaVa=' + show(ÇaVa)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
