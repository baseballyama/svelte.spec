<script>
	let plain = 'a';
</script>

<input bind:value={plain} />
<button onclick={() => console.log(plain)}>log</button>
<p>{plain}</p>
