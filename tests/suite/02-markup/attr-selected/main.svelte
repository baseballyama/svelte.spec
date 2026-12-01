<script>
	let s = $state(false);
</script>

<button onclick={() => (s = !s)}>go</button>
<select><option>a</option><option selected={s}>b</option></select>
