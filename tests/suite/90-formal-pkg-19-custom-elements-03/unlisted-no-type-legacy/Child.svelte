<svelte:options customElement={{ tag: 'ce-f-p1903-unlisted-no-type-legacy', props: { listed: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	export let unlisted = true;
	export let listed = true;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'unlisted') unlisted = value;
		if (name === 'listed') listed = value;
	}
</script>

<i>{id}</i><p>{'unlisted=' + show(unlisted) + '|' + 'listed=' + show(listed)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
