<script context="module">
	let m = 0;
	export function bump() {
		m += 1;
	}
</script>

<script>
	$: doubled = m * 2;
</script>

{doubled}
