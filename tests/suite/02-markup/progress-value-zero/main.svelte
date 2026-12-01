<script>
	let v = $state(0);
	let o = $state({ value: 0 });
</script>

<progress value={v}></progress>
<progress {...o}></progress>
