<script>
	let { x = $bindable(), ...rest } = $props();
</script>

<p>{typeof x} {Object.keys(rest).length}</p>
