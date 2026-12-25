<svelte:options customElement={{ tag: 'ce-f-p1903-renamed-props', props: { n: { type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["count","flag","on"];
</script>

<script>
	let { n: count = $bindable(), "is-on": on = false, Flag: other = true, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'n') count = value;
		if (name === 'is-on') on = value;
		if (name === 'Flag') other = value;
	}
</script>

<i>{id}</i><p>{'n=' + show(count) + '|' + 'is-on=' + show(on) + '|' + 'Flag=' + show(other)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
