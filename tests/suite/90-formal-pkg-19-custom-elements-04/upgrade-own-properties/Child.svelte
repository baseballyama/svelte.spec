<svelte:options customElement={{ props: { extra: {}, num: { reflect: true, type: "Number" }, on: { attribute: "data-on", reflect: true, type: "Boolean" }, side: { type: "Number" }, unset: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["extra","side","unset"];
</script>

<script>
	let { num = 3, on, plain = "f", ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'num') num = value;
		if (name === 'on') on = value;
		if (name === 'plain') plain = value;
	}
</script>

<i>{id}</i><p>{'num=' + show(num) + '|' + 'on=' + show(on) + '|' + 'plain=' + show(plain)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
