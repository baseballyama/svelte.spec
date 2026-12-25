<svelte:options customElement={{ tag: 'ce-f-p1903-host-019', props: { flag: { attribute: "data-flag", type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-flag","data-x"];
</script>

<script>
	let { flag = 3, Äb = $bindable(), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'flag') flag = value;
		if (name === 'Äb') Äb = value;
	}
</script>

<i>{id}</i><p>{'flag=' + show(flag) + '|' + 'Äb=' + show(Äb)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
