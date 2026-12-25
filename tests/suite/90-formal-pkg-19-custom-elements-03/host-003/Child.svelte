<svelte:options customElement={{ tag: 'ce-f-p1903-host-003', props: { n: { type: "Object" }, a: { type: "Number" }, flag: { attribute: "data-flag", type: "String" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","foobar"];
</script>

<script>
	export let n = true;
	export let a;
	export let flag;
	export let fooBar = 3;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'n') n = value;
		if (name === 'a') a = value;
		if (name === 'flag') flag = value;
		if (name === 'fooBar') fooBar = value;
	}
</script>

<i>{id}</i><p>{'n=' + show(n) + '|' + 'a=' + show(a) + '|' + 'flag=' + show(flag) + '|' + 'fooBar=' + show(fooBar)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
