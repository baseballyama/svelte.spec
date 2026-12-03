<script>
	let { x } = $props();
	let v = $state();
</script>

<my-el bind:textContent={v}></my-el>
