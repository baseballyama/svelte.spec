<script>
	let { x } = $props();
	let v = $state();
</script>

<my-el bind:innerText={v}></my-el>
