<script module>
	let d = $derived(Object(1));
	console.log(typeof d, `${d}`);
	new Map([[d, 1]]);
</script>
