<svelte:options customElement={{ tag: 'ce-f-p1903-host-018', props: { Äb: {}, flag: { attribute: "data-flag", reflect: true, type: "Object" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","Äb","äb"];
</script>

<script>
	let { flag = "x", n = $bindable(true), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'flag') flag = value;
		if (name === 'n') n = value;
	}
</script>

<i>{id}</i><p>{'flag=' + show(flag) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
