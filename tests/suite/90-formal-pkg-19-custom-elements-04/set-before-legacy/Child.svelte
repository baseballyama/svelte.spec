<svelte:options customElement={{ tag: 'ce-f-p1904-set-before-legacy', props: { a: { type: "Number" }, c: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["c"];
</script>

<script>
	export let a = 3;
	export let b = 5;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'b') b = value;
	}
</script>

<i>{id}</i><p>{'a=' + show(a) + '|' + 'b=' + show(b)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
