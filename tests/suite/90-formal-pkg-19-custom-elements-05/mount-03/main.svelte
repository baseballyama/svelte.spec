<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	export let a = null;
	export let b = "f";
	export let c = "f";
	$: console.log('0 ' + 'a=' + show(a) + '|' + 'b=' + show(b));
	$: console.log('1 ' + 'b=' + show(b) + '|' + 'c=' + show(c));
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'b') b = value;
		if (name === 'c') c = value;
	}
</script>

<p>{'a=' + show(a) + '|' + 'b=' + show(b) + '|' + 'c=' + show(c)}</p>
