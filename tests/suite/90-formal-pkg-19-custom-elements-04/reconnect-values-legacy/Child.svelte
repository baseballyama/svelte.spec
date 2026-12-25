<svelte:options customElement={{ tag: 'ce-f-p1904-reconnect-values-legacy', props: { kept: { reflect: true, type: "Number" }, lost: { type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	export let kept;
	export let lost;
	export let fallen = "f";
	const id = ++created;
	export function assign(name, value) {
		if (name === 'kept') kept = value;
		if (name === 'lost') lost = value;
		if (name === 'fallen') fallen = value;
	}
</script>

<i>{id}</i><p>{'kept=' + show(kept) + '|' + 'lost=' + show(lost) + '|' + 'fallen=' + show(fallen)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
