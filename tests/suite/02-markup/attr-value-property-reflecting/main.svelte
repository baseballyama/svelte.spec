<script>
	let v = $state('a');
</script>

<button onclick={() => (v = 'b')}>go</button>
<input type="hidden" value={v} />
<input type="submit" value={v} />
<input type="checkbox" value={v} />
<input type="radio" value={v} />
<input type="text" value={v} />
