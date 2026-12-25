<svelte:options customElement={{ tag: 'ce-f-p1903-unlisted-no-type', props: { listed: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { unlisted = false, listed = false, on = true, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'unlisted') unlisted = value;
		if (name === 'listed') listed = value;
		if (name === 'on') on = value;
	}
</script>

<i>{id}</i><p>{'unlisted=' + show(unlisted) + '|' + 'listed=' + show(listed) + '|' + 'on=' + show(on)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
