<svelte:options customElement={{ tag: 'ce-f-p1903-unknown-attributes-legacy', props: { n: { type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","id"];
</script>

<script>
	export let n = 1;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'n') n = value;
	}
</script>

<i>{id}</i><p>{'n=' + show(n)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
