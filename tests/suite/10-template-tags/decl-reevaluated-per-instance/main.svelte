<script>
	let k = $state(1);
</script>

<button onclick={() => k++}>next</button>
{#key k}
	{const plain = k * 10}
	{let count = $state(k * 100)}
	<p>{plain} {count}</p>
{/key}
