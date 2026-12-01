<script>
	let stops = 1;
</script>

<div onclick={() => console.log('outer')}>
	<button
		onclick={(e) => {
			console.log('button');
			if (stops-- > 0) e.stopPropagation();
		}}>x</button
	>
</div>
