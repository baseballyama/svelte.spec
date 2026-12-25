<script>
	let x = 0;
</script>

<button onclick={async () => {
	for await (const i of [1]) x += i;
}}>a</button>
