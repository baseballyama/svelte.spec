<script>
	let { onclick, onping = () => console.log('default') } = $props();
	const d = $derived(onclick);
</script>

<button onclick={onclick}>prop</button>
<button onclick={d}>derived</button>
<p onping={onping}></p>
