<svelte:options customElement={{ tag: 'ce-f-p1903-set-array-bindable', props: { b: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { b = $bindable(), late = $bindable(), plain, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'b') b = value;
		if (name === 'late') late = value;
		if (name === 'plain') plain = value;
	}
</script>

<i>{id}</i><p>{'b=' + show(b) + '|' + 'late=' + show(late) + '|' + 'plain=' + show(plain)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
