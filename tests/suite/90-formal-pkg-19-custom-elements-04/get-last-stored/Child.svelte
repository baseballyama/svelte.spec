<svelte:options customElement={{ tag: 'ce-f-p1904-get-last-stored', props: { plain: {}, back: { reflect: true, type: "Number" }, extra: { type: "Number" }, late: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["extra","late"];
</script>

<script>
	let { plain = "f", back, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'plain') plain = value;
		if (name === 'back') back = value;
	}
</script>

<i>{id}</i><p>{'plain=' + show(plain) + '|' + 'back=' + show(back)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
