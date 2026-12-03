<script>
	let { label } = $props();
	let local = $state(0);
</script>

<button onclick={() => local++}>B {label} {local}</button>
