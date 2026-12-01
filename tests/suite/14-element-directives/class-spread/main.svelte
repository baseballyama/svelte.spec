<script>
	let props = $state({ class: 'p q', id: 'x' });
	let on = $state(true);
</script>

<button onclick={() => (on = !on)}>toggle</button>
<button onclick={() => (props = { class: { q: true, r: true } })}>props</button>
<div {...props} class:p={!on} class:s={on}></div>
