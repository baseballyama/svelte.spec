<script>
	let { x } = $props();
	let v = $state();
</script>

<my-el bind:focused={v}></my-el>
