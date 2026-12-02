<script>
	let obj = $state({ a: 0, b: 0, list: [1] });
	$effect(() => {
		console.log('a', obj.a);
	});
	$effect(() => {
		console.log('length', obj.list.length);
	});
</script>

<button onclick={() => obj.b++}>b</button>
<button onclick={() => (obj.list[0] = 5)}>item</button>
<button onclick={() => obj.list.push(2)}>push</button>
<button onclick={() => obj.a++}>a</button>
