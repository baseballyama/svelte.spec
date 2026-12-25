<script>
	let v = $state('\nx');
	let w = $state('\n\n');
</script>

<textarea bind:value={v}></textarea>
<textarea bind:value={w}>child</textarea>
<textarea bind:value={v} defaultValue="default"></textarea>
