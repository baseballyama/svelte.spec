<script>
	let { x } = $props();
	let v = $state();
</script>

<my-el bind:activeElement={v}></my-el>
