<script>
	let a = 1;
	if (a) {
		$: b = a;
	}
	export let x;
</script>

{a}{x}
