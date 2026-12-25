<svelte:options customElement={{ tag: 'ce-f-p1904-reflect-plain', props: { num: { reflect: true, type: "Number" }, text: { reflect: true, type: "String" }, bare: { reflect: true } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { num, text, bare, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'num') num = value;
		if (name === 'text') text = value;
		if (name === 'bare') bare = value;
	}
</script>

<i>{id}</i><p>{'num=' + show(num) + '|' + 'text=' + show(text) + '|' + 'bare=' + show(bare)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
