<script>
	let props = $state({ id: 'p' });
</script>

<p {...props}>p</p>
<button onclick={() => (props = { id: 'p', ondblclick: () => console.log('spread dblclick') })}>add</button>
