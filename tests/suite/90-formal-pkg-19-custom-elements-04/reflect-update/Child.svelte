<svelte:options customElement={{ tag: 'ce-f-p1904-reflect-update', props: { on: { reflect: true, type: "Boolean" }, num: { reflect: true, type: "Number" }, other: { attribute: "data-other", reflect: true } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-other"];
</script>

<script>
	let { on, num, other = $bindable(), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'on') on = value;
		if (name === 'num') num = value;
		if (name === 'other') other = value;
	}
</script>

<i>{id}</i><p>{'on=' + show(on) + '|' + 'num=' + show(num) + '|' + 'other=' + show(other)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
