<script>
	let value = $state(1);
</script>

<button onclick={() => value++}>inc</button>
<output>{#await value then v}<b>{v}</b>{/await}</output>
