<script>
	let x = 1;
	const f = (node) => console.log(node.title);
</script>

<p title="{x}"{@attach f}></p>
