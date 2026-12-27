<script>
	let s = $state({ value: '<s>', id: 'i' });
	let d = $state({ defaultValue: 'sp' });
</script>

<textarea {...s}></textarea>
<textarea {...d}></textarea>
