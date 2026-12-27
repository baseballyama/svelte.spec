<script>
	let props = $props();
	let { a } = props;
	console.log(props.b, () => props.c);
</script>

{a}
