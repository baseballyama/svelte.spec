<svelte:options customElement={{ tag: 'ce-f-p1904-reflect-initial-no-flush', props: { num: { reflect: true, type: "Number" }, text: { attribute: "data-text", reflect: true } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { num = 3, text = "t", ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'num') num = value;
		if (name === 'text') text = value;
	}
</script>

<i>{id}</i><p>{'num=' + show(num) + '|' + 'text=' + show(text)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
