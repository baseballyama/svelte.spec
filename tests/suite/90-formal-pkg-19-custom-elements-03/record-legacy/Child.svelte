<svelte:options customElement={{ tag: 'ce-f-p1903-record-legacy', props: { n: { reflect: true, type: "Number" }, late: { type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	export let n;
	export let late = 1;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'n') n = value;
		if (name === 'late') late = value;
	}
</script>

<i>{id}</i><p>{'n=' + show(n) + '|' + 'late=' + show(late)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
