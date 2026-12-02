<script>
	let backgroundColor = $state(255);
	let { ...rest } = $props();
</script>

<button onclick={() => (backgroundColor = 128)}>change</button>
<div style:background-color="rgb({backgroundColor}, 0, 0)" {...rest}></div>
