<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	export let a = 1;
	export let b = 1;
	export let c = 1;
	$: console.log('0 ' + 'a=' + show(a) + '|' + 'c=' + show(c));
	$: console.log('1 ' + 'b=' + show(b) + '|' + 'c=' + show(c));
	$: console.log('2 ' + 'a=' + show(a) + '|' + 'c=' + show(c));
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'b') b = value;
		if (name === 'c') c = value;
	}
</script>

<p>{'a=' + show(a) + '|' + 'b=' + show(b) + '|' + 'c=' + show(c)}</p>
