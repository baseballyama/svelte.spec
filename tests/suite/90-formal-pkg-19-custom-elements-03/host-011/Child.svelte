<svelte:options customElement={{ tag: 'ce-f-p1903-host-011', props: { flag: { reflect: true, type: "Array" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { flag, list = $bindable(), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'flag') flag = value;
		if (name === 'list') list = value;
	}
</script>

<i>{id}</i><p>{'flag=' + show(flag) + '|' + 'list=' + show(list)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
