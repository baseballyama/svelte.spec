<script>
	let d = $state('x');
</script>

<button onclick={() => (d = 'y')}>go</button>
<input defaultValue={d} />
<input type="checkbox" defaultChecked={d === 'y'} />
