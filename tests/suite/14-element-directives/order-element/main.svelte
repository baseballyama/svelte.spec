<script>
	const act = (label) => (node) => console.log(label);
	const a = act('a');
	const c = act('c');
	const e = act('e');
</script>

<div use:a {@attach act('b')} use:c {@attach act('d')} use:e></div>
