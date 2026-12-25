<svelte:options customElement={{ tag: 'ce-f-p1904-same-value', props: { on: { reflect: true, type: "Boolean" }, seven: { reflect: true, type: "Number" }, nan: { reflect: true, type: "Number" }, local: { reflect: true, type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { on, seven, nan, local, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'on') on = value;
		if (name === 'seven') seven = value;
		if (name === 'nan') nan = value;
		if (name === 'local') local = value;
	}
</script>

<i>{id}</i><p>{'on=' + show(on) + '|' + 'seven=' + show(seven) + '|' + 'nan=' + show(nan) + '|' + 'local=' + show(local)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
