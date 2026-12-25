<svelte:options customElement={{ tag: 'ce-f-p1903-shared-attribute', props: { first: { attribute: "k", type: "Number" }, second: { attribute: "k" }, low: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["k"];
</script>

<script>
	let { second = "f", first, low, LOW = "g", ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'second') second = value;
		if (name === 'first') first = value;
		if (name === 'low') low = value;
		if (name === 'LOW') LOW = value;
	}
</script>

<i>{id}</i><p>{'second=' + show(second) + '|' + 'first=' + show(first) + '|' + 'low=' + show(low) + '|' + 'LOW=' + show(LOW)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
