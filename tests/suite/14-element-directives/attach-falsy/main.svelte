<script>
	let enabled = false;
	const a = (node) => console.log('attached');
</script>

<div {@attach false} {@attach undefined} {@attach null} {@attach 0} {@attach ''} {@attach NaN} {@attach enabled && a}></div>
