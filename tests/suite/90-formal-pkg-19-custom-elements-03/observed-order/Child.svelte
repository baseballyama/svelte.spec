<svelte:options customElement={{ tag: 'ce-f-p1903-observed-order', props: { zeta: {}, Ünit: { attribute: "data-ä" }, camelProp: {}, ÉTÉ: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["az","camelProp","camelprop","data-ä","ÉTÉ","Ünit","äb","été","ünit","σας"];
</script>

<script>
	let { beta, Äb, zeta, ΣΑΣ, aZ, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'beta') beta = value;
		if (name === 'Äb') Äb = value;
		if (name === 'zeta') zeta = value;
		if (name === 'ΣΑΣ') ΣΑΣ = value;
		if (name === 'aZ') aZ = value;
	}
</script>

<i>{id}</i><p>{'beta=' + show(beta) + '|' + 'Äb=' + show(Äb) + '|' + 'zeta=' + show(zeta) + '|' + 'ΣΑΣ=' + show(ΣΑΣ) + '|' + 'aZ=' + show(aZ)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
