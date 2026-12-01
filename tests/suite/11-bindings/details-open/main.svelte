<script>
	let open = $state(true);
</script>

<details bind:open>
	<summary>s</summary>
</details>
<button onclick={() => (open = false)}>close</button>
<output>{open}</output>
