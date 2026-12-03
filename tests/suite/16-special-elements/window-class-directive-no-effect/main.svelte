<script>
	let on = $state(true);
	let color = $state('red');
</script>

<svelte:body class:dark={on} style:color={color} />
<svelte:document class:dark={on} style:color={color} />
<svelte:window class:dark={on} style:color={color} />
<button onclick={() => { on = !on; color = color === 'red' ? 'blue' : 'red'; }}>toggle</button>
