<script>
	let d = $state('x');
</script>

<button onclick={() => (d = 'y')}>go</button>
<textarea defaultValue={d}>content</textarea>
