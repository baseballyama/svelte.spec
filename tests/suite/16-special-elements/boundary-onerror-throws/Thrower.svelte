<script>
	let { when = 'init', code = 'boom' } = $props();
	if (when === 'init') throw new Error(code);
</script>

<p>child</p>
