<script>
	let props = $state({ style: 'color: blue; left: 1px', id: 'x' });
	let on = $state(true);
</script>

<button onclick={() => (on = !on)}>toggle</button>
<button onclick={() => (props = { style: 'color: black; top: 2px' })}>props</button>
<p {...props} style:color={on ? 'red' : null}></p>
