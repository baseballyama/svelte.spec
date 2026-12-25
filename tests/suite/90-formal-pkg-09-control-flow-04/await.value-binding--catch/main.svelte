<script>
	let x = 1, v = 1, w = 2;
	let list = [{ a: 1, b: [1, 2, 3] }];
	let p = Promise.resolve(1);
</script>

{#await p}a{:catch { message }}<button onclick={() => message++}>a</button>{/await}
