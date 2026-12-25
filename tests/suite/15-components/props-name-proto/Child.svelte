<script>
	let props = $props();
</script>

<p>{Object.keys(props).join()}|{String(props.__proto__)}</p>
