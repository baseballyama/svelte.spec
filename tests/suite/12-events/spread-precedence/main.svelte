<script>
	const spread = { onclick: () => console.log('spread') };
</script>

<button onclick={() => console.log('attribute')} {...spread}>a</button>
<button {...spread} onclick={() => console.log('attribute')}>b</button>
