<script>
	const handlers = { current: () => console.log('a') };
	let state_handler = $state(() => console.log('x'));
</script>

<button onclick={handlers.current}>member</button>
<button onclick={state_handler}>state</button>
<button onclick={() => { handlers.current = () => console.log('b'); state_handler = () => console.log('y'); }}>change</button>
