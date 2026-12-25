<svelte:options customElement={{ tag: 'ce-f-p1904-reflect-initial', props: { num: { reflect: true, type: "Number" }, flag: { reflect: true }, off: { reflect: true }, list: { attribute: "data-list", reflect: true, type: "Array" }, camelCase: { reflect: true }, none: { reflect: true }, set: { reflect: true, type: "Object" }, unlisted: { reflect: true } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["unlisted"];
</script>

<script>
	let { num = 3, flag = true, off = false, list = [1,2], camelCase = "c", none, set = null, silent = "x", ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'num') num = value;
		if (name === 'flag') flag = value;
		if (name === 'off') off = value;
		if (name === 'list') list = value;
		if (name === 'camelCase') camelCase = value;
		if (name === 'none') none = value;
		if (name === 'set') set = value;
		if (name === 'silent') silent = value;
	}
</script>

<i>{id}</i><p>{'num=' + show(num) + '|' + 'flag=' + show(flag) + '|' + 'off=' + show(off) + '|' + 'list=' + show(list) + '|' + 'camelCase=' + show(camelCase) + '|' + 'none=' + show(none) + '|' + 'set=' + show(set) + '|' + 'silent=' + show(silent)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
