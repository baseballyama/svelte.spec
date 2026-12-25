<script>
	const object = $state({ a: 1 });
	const list = $state([1]);
	const own = $state({ toString: null });

	function show() {
		console.log(typeof object.toString, 'toString' in object, typeof list.at, typeof own.toString);
	}

	function remove() {
		console.log(delete object.toString, delete list.at, delete own.toString);
	}
</script>

<button onclick={show}>show</button>
<button onclick={remove}>delete</button>
<button onclick={() => (object.toString = () => 'own')}>assign</button>
