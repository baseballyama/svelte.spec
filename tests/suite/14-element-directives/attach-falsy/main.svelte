<script>
	let enabled = false;
	const a = (node) => console.log('attached');
</script>

<div {@attach false} {@attach undefined} {@attach null} {@attach 0} {@attach ''} {@attach NaN} {@attach 0n} {@attach enabled && a}></div>
