<script>
	const action = () => {};
	let stop = $state(false);
</script>

<div use:action onclick={() => console.log('container')} onkeydown={() => {}}>
	<div use:action onclick={() => console.log('div 1')}>
		<div onclick={() => console.log('div 2')}>
			<button onclick={(e) => { console.log('button'); if (stop) e.stopPropagation(); }}>b</button>
		</div>
	</div>
</div>
<input type="checkbox" bind:checked={stop} />
