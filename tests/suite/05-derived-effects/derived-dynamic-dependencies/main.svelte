<script>
	let flag = $state(true);
	let a = $state(1);
	let b = $state(2);
	let d = $derived.by(() => {
		console.log('compute');
		return flag ? a : b;
	});
</script>

<button onclick={() => flag = !flag}>flag</button>
<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
<output>{d}</output>
