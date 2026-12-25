<svelte:options customElement={{ tag: 'ce-f-p1904-reflect-update-legacy', props: { on: { reflect: true, type: "Boolean" }, num: { reflect: true, type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	export let on = false;
	export let num;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'on') on = value;
		if (name === 'num') num = value;
	}
</script>

<i>{id}</i><p>{'on=' + show(on) + '|' + 'num=' + show(num)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
