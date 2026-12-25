<svelte:options customElement={{ tag: 'ce-f-p1903-name-configured', props: { label: { attribute: "data-label" }, count: { attribute: "n", type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-label","n"];
</script>

<script>
	let { label, count = 3, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'label') label = value;
		if (name === 'count') count = value;
	}
</script>

<i>{id}</i><p>{'label=' + show(label) + '|' + 'count=' + show(count)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
