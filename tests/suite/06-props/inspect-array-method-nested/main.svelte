<script>
	let list = $state([3, 1, 2]);
	let compared = $state([]);

	$inspect(list).with((type, value) => console.log(type, value));

	function sort() {
		list.sort((a, b) => {
			compared.push(a - b);
			return a - b;
		});
	}
</script>

<button onclick={sort}>sort</button>
