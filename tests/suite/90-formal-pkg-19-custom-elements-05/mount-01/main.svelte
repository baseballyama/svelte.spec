<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	export let a = "f";
	export let b = null;
	$: console.log('0 ' + 'a=' + show(a) + '|' + 'b=' + show(b));
	$: console.log('1 ' + 'b=' + show(b));
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'b') b = value;
	}
</script>

<p>{'a=' + show(a) + '|' + 'b=' + show(b)}</p>
