<script>
	let { rest = {} } = $props();
	let open = $state(false);
</script>

<details {...rest} bind:open ontoggle={() => console.log(open)}></details>
