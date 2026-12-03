<script module>
	let m = 1;
	export function setM(v) {
		m = v;
	}
</script>

<script>
	$: double = m * 2;
</script>

<p>{double}</p>
