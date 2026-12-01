<script>
	let open = $state(false);
</script>

<details bind:open ontoggle={() => console.log('ontoggle', open)}></details>
