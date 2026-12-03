<script>
	let to_check = $state('keep');
</script>

<input type="checkbox" name="lang" value="keep" checked={to_check === 'keep'} />
<input type="checkbox" name="other" value="drop" checked={to_check === 'drop'} />
<button onclick={() => (to_check = 'drop')}>drop</button>
