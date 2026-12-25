<script module>
	const read = () => typeof s;
</script>

<script>
	const r = () => typeof s;
</script>

{#snippet s()}<b>s</b>{/snippet}

<i>{read()}</i><i>{r()}</i><i>{typeof s}</i>
