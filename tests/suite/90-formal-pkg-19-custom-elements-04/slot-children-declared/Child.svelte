<svelte:options customElement={{ tag: 'ce-f-p1904-slot-children-declared', props: {  } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v === 'function' ? 'function' : typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { children = "f", ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'children') children = value;
	}
</script>

<i>{id}</i><p>{'children=' + show(children)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q><slot />
