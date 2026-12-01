<script>
	let a = $state(false);
	let b = $state(false);
</script>

<details ontoggle={() => console.log('a ' + a)} bind:open={a}></details>
<details bind:open={b} ontoggle={() => console.log('b ' + b)}></details>
