<script>
	let open = $state();
</script>

<details bind:open><summary>s</summary>content</details>
<button onclick={() => (open = 1)}>one</button>
<output>{String(open)}</output>
