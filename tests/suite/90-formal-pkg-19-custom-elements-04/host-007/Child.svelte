<svelte:options customElement={{ tag: 'ce-f-p1904-host-007', props: { fooBar: { attribute: "data-foobar", reflect: true, type: "String" }, a: { reflect: true, type: "Array" }, flag: { attribute: "data-flag", reflect: true, type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-foobar"];
</script>

<script>
	let { fooBar, a = false, flag = $bindable(7), extra = true, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'fooBar') fooBar = value;
		if (name === 'a') a = value;
		if (name === 'flag') flag = value;
		if (name === 'extra') extra = value;
	}
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'a=' + show(a) + '|' + 'flag=' + show(flag) + '|' + 'extra=' + show(extra)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
