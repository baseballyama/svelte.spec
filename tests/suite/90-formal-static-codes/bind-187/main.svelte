<script>
	let { x } = $props();
	let v = $state();
</script>

<my-el bind:innerHTML={v}></my-el>
