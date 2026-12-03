<script>
	let { get } = $props();
	const d = $derived(get() * 2);

	function fade() {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<div out:fade|global><button onclick={() => console.log(d)}>read</button></div>
