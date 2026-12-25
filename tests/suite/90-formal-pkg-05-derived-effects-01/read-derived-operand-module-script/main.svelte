<script module>
	let d = $derived(Object(1));
	let e = d + 1;
	let g = $derived(() => d);
	console.log(() => [e, g]);
</script>
