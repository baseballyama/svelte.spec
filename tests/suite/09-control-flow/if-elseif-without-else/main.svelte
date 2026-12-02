<script>
	let n = $state(0);
</script>

<button onclick={() => n++}>next</button>
<output>{#if n === 1}one{:else if n === 2}two{:else if n === 3}three{/if}</output>
