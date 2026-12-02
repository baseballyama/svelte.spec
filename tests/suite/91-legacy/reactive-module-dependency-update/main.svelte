<script context="module">
	let m = 0;
	export function bump() {
		m++;
	}
</script>

<script>
	$: doubled = m * 2;
	$: tripled = m * 3;
</script>

{doubled}{tripled}
